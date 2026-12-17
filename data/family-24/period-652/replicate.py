"""Optional reproduction of the discovery screens. The proofs and blank
replays do not require a GPU or depend on a negative search result."""
from pathlib import Path
from collections import Counter
import subprocess,hashlib,sys
import edges,summarise,rescreen
src=Path(__file__).resolve().parent
read=summarise.read
write=summarise.write

def totals(raw,plans):
    summarise.condense(raw,plans)
    result=[]
    others=[]
    for plan,data in zip(plans,read(raw/'screen.csv'),strict=True):
        path=raw/plan['name']
        a=int(plan['first_index'])
        b=int(plan['stop_index'])
        pop=b-a
        assert plan['name']==data['name']
        fallback=Counter()
        censored=int(data['edge_exits'])
        if plan['mode']=='metal':
            digest=hashlib.sha256()
            i=a-1
            with (path/'marks.tsv').open('rb') as f:
                for line in f:
                    digest.update(line)
                    j,c=map(int,line.split())
                    assert i<j<b and c in (1,2,3)
                    i=j
                    fallback[c]+=1
            tag=digest.hexdigest()
            final=(path/'gpu.log').read_text().splitlines()[-1].split()
            assert list(map(int,final[:5]))==[pop,pop-sum(fallback.values()),fallback[1],fallback[2],fallback[3]]
            assert int(data['words'])==sum(fallback.values())
        else:
            tag=''
            assert 0<=pop-int(data['words'])<=1
        extra=(path/'checked.out').read_text().splitlines()
        for row in extra:
            _,word,t,j,x,y,h=row.split()
            others.append(dict(scan=plan["name"],rule=word,time=t,index=j,x=x,y=y,heading=h))
            assert int(plan['n'])==8 and int(j)%7!=3
        result.append(dict(name=plan['name'],population=pop,candidates=fallback[1],
            grid=fallback[2],count_limit=fallback[3],cpu_edges=censored,other_splits=len(extra),marks_sha256=tag))
    write(raw/'filters.csv',result)
    write(raw/'other_phases.csv',others)
    if (raw/'controls').exists():
        assert rescreen.hits(raw/'controls')==rescreen.hits(raw/'nineA')
        print('All pilot positives match after CPU replay.')

def repeat(raw,workers):
    raw.mkdir()
    plans=read(src/'plans.csv')
    for name,n in [('gate',8),('paired',9),('edge',8),('edge',9)]:
        subprocess.run(['c++','-O3','-std=c++17','-DLANES=8',f'-DREF={n}',src/(name+'.cpp'),'-o',raw/(name+str(n))],check=True)
    subprocess.run(['clang++','-O3','-fobjc-arc','-std=c++17','-framework','Metal',
                    '-framework','Foundation',src/'filter.mm','-o',raw/'filter'],check=True)
    for p in plans:
        out=raw/p['name']
        first=int(p['first_index'])
        stop=int(p['stop_index'])
        n=int(p['n'])
        clock=p['clocks']
        app=raw/('gate8' if n==8 else 'paired9')
        panel=src/('gate8.txt' if n==8 else 'targets9.txt')
        with (raw/(p['name']+'.log')).open('x') as log:
            if p['mode']=='metal':
                out.mkdir()
                with (out/'marks.tsv').open('x')as marks,(out/'gpu.log').open('x')as timers:
                    subprocess.run([raw/'filter',str(first),str(stop-first),clock,'8192','168'],
                                   stdout=marks,stderr=timers,check=True)
                subprocess.run([sys.executable,'-B',src/'rescreen.py',out,clock,str(workers),app,panel],stdout=log,check=True)
            else:
                arguments=[p['n'],p['min_letters']]
                arguments+=([p['prefix']] if p['mode']=='cluster' else [p['min_rights'],p['max_rights'],str(first),str(stop)])
                subprocess.run([sys.executable,'-B',src/(p['mode']+'.py'),app,panel,out,clock,str(workers),*arguments],stdout=log,check=True)
        edges.rerun(out,n,int(clock),workers,raw/f'edge{n}',src/f'targets{n}.txt')
    totals(raw,plans)
    for name in ['screen','filters','proposals','other_phases']:
        assert (raw/(name+'.csv')).read_bytes()==(src/(name+'.csv')).read_bytes()

if __name__=='__main__':
    assert __debug__
    repeat(Path(sys.argv[1]).resolve(),int(sys.argv[2]))
