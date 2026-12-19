"""Check the fifteen-letter reference census and its compiled blank witnesses."""
from pathlib import Path
import argparse,subprocess,sys,tempfile
from collections import Counter
import verify_period732 as old
from verify_period732 import (ROOT,LIB,read_rows,name,split,strings,target,targets,prefix_table,
    record,window,replay,primitive,approach,boundary,collar,SID,exceptional)
BASE=ROOT/'data/family-24/period-1132'
sys.path.insert(0,str(BASE))
import widths15,proof1132,all1132,ledger1132,finish17,replicate1132,chain17,examples21,census,cuts,swap,excursions17
sys.path.insert(1,str(BASE.parent/"period-812"))
import tree812
from proof1132 import label
def rows(file):return read_rows(BASE/(file+'.csv'))
def typed(r):return {k:v if k in ('rule','source','shape_id','traversal_id')else int(v)for k,v in r.items()}
def audit(mod,expected=None):
    src=(BASE/(mod+'.lean')).read_text()
    if expected is not None:assert src==expected,mod
    assert not any(x in src for x in ('sorry','admit','axiom ','native_decide'))
    log=' '.join((BASE/(mod+'.txt')).read_text().split())
    assert 'error:' not in log and 'sorry' not in log and 'warning:' not in log
    assert log.count('depends on axioms')==src.count('#print axioms')>0
    for a in log.split('depends on axioms: ')[1:]:
        assert a.startswith(('[propext, Classical.choice, Quot.sound]','[propext, Quot.sound]','[propext]'))


def trees(heavy):
    import os
    for q in rows('sixth'):
        p=q['source'][5:]
        size=205+int(p!='A')
        prior=read_rows(BASE.parent/'period-1052'/('more180.csv' if p=='A' else 'more181.csv'))[int(p=='C')]
        assert q['rule'][99:99+size]==prior['rule'][93:]
        name=f't{p}d26'
        group=[r for r in rows('sixth')+rows('extra') if r['source'][5]==p]
        assert all(r['rule'].startswith(q['rule'][:99+size]) for r in group)
        assert {(r['rule'][99+size:],r['time'],r['x'],r['y'],r['heading'])for r in group if len(r['rule'])<=99+size+26}=={(r['added'],r['entrance'],r['x'],r['y'],r['heading'])for r in rows(name+'success')}
        assert all(r['period']=='900' for r in rows(name+'out'))
        finish17.certify(BASE,BASE,p,26,False)
    assert len(rows('entrances'))==5213+sum(len(rows(f't{p}d26out')) for p in 'ABC')
    assert all(q['next_front']=='1' for q in rows('entrances'))
    if heavy:
        here=Path.cwd()
        with tempfile.TemporaryDirectory() as tmp:
            try:
                os.chdir(tmp)
                wd=Path('work')
                wd.mkdir()
                Path('targets17.txt').write_text(targets.table(17))
                for f,g in [('tree','tree17'),('resolve','resolve'),('identify','identify')]:
                    subprocess.run(['c++','-O3','-std=c++17','-DREF=17',BASE/(f+'.cpp'),'-o',wd/g],check=True)
                for p in 'ABC':
                    finish17.certify(BASE,wd,p,26,True)
                    for suff in ('later','out','success'):
                        f=f't{p}d26{suff}.csv'
                        assert (wd/f).read_bytes()==(BASE/f).read_bytes()
                assert [strings(q) for q in census.census(BASE,wd/'identify')]==rows('entrances')
                for r in rows('rivals'):
                    result=subprocess.check_output([wd/'resolve','600000'],input=r['rule']+'\n',text=True).split()
                    assert result[:3]==['locked',r['rule'],r['period']] and result[-1]==r['full']
            finally:os.chdir(here)

def other(mods):
    def inspect(name,expected=None):
        assert name not in mods
        mods.add(name)
        audit(name,expected)
    assert [strings(q) for q in cuts.listcuts(BASE)]==rows("cuts")
    assert [strings(q) for q in excursions17.replay(BASE)]==rows('exchange')
    inspect('Swap',swap.source(BASE))
    for key in cuts.labels:inspect('Cut'+key,cuts.source(BASE,key))
    inspect('All1132',all1132.join(BASE))
    for name in ['Twenty','Lift21','Separation']:inspect(name)
    for q in rows('sixth')+rows('extra'):
        inspect('Six'+q['source'][5:],chain17.source(BASE,q))
    for q in rows('rivals'):
        inspect('Rival'+q['period'],examples21.module(q))
    assert [q["period"]for q in rows('rivals')]==['788','844','900']
    for q,r in zip(read_rows(BASE.parent/'period-1052'/'obstructions.csv'),rows('rivals')[:2]):
        assert all(q[k]==r[k]for k in ('rule','full','period'))
    q,=rows('competing')
    r=rows('rivals')[-1]
    assert q['rule']==r['rule'] and q['time']==r['T'] and q['full']==r['full']
    z=typed(q)
    assert primitive(z['rule'])==z['rule']
    folder=BASE/'Rival900'
    trace,_=record(z,folder/'trace.csv')
    assert window(z,folder,trace)==(z['path']-1,z['full']+3*z['period'])
    assert (ROOT/'shapes'/(z['shape_id'][:20]+'.html')).is_file()
    assert (folder/'plate.png').read_bytes().startswith(b'\x89PNG')


def certificate(args):
    i,q,blank=args
    m,s=proof1132.script(q)
    audit(m,s)
    z=typed(q);w=z['rule'];t=z['time'];d=split(z)
    n=z['n'];j=targets.splits(n).index(d)
    assert z['order']==min(j,len(targets.splits(n))-1-j)
    assert z['certified_from']==t and z['length']==len(w) and primitive(w)==w
    assert z['shape_id']==SID and z['period']==80*n-68 and n in (15,17)
    if n==15:assert z['order']==i
    folder=BASE/m
    tr,u=record(z,folder/'trace.csv')
    assert window(z,folder,tr)==(z['path']-1,z['full']+3*z['period'])
    assert (u+u).find(exceptional(n,d)+exceptional(n,target.flip(n,d)))==(t-z['full'])%z['period']
    assert (folder/'plate.png').read_bytes().startswith(b'\x89PNG\r\n\x1a\n')
    if blank:tree812.recorded(q)
    if n!=15:return m,None
    return m,([strings(k)for k in approach.check_case(q)],strings(boundary.observe(q)),strings(collar.profile(q)))

def check(blank,raw,jobs):
    assert __debug__
    fixed=rows('fixed15');caps=rows('bounds')
    assert len(fixed)==924==len({q['traversal_id']for q in fixed})
    assert (BASE/'targets15.txt').read_text()==targets.table(15)
    assert [strings(r)for r in widths15.widths(BASE)]==rows('lengths')
    bound=max(int(q['threshold'])for q in fixed)
    mods=set()
    other(mods)
    trees(blank)
    for i,(q,b,r,s)in enumerate(zip(fixed,caps,rows('orders'),rows('sources'),strict=True)):
        assert r['blank']=='proved' and int(r['order'])==i==int(q['order'])==int(s['order'])
        assert split(r)==targets.splits(15)[i]
        assert tuple(int(r['partner_'+a])for a in 'abc')==target.flip(15,split(r))
        assert all(q[k]==v for k,v in b.items() if k!='B') and b['B']==q['threshold']
        assert (r['rule'],r['path'],r['proof_clock'])==(q['rule'],q['path'],q['time'])
        assert s['rule']==q['rule'] and target.cycle(s['source_word'],int(q['peak']))==target.cycle(q['rule'],int(q['peak']))
        for d in (split(r),target.flip(15,split(r))):
            assert target.lookup(15,d,len(q['rule']))==(q['rule'],int(q['time']),split(q))
            for k in {387,388,389,bound,bound+1,bound+9,*target.direct_lengths(15,d)}:
                a,t,phase=target.lookup(15,d,k)
                w=target.extend(a,k)
                assert len(w)==k and primitive(w)==w and phase==split(q) and int(q['time'])==t
                assert target.cycle(w,int(q['peak']))==target.cycle(q['rule'],int(q['peak']))
    print('Matched both phases of all 924 orders and the short cyclic spellings.',flush=True)
    cases=fixed+rows("sixth")+rows("extra")
    gates=[];visits=[];collars=[]
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(jobs) as pool:
        work=[(i,q,blank)for i,q in enumerate(cases)]
        for i,(m,checks) in enumerate(pool.map(certificate,work,chunksize=4)):
            assert m not in mods
            mods.add(m)
            if checks is not None:
                g,v,c=checks
                gates.extend(g)
                visits.append(v)
                collars.append(c)
            if (i+1)%100==0:print(i+1,'witnesses verified',flush=True)
    assert len(mods)==len(cases)+11+len(rows("sixth"))+len(rows("extra")) and sorted(mods)==(BASE/'modules.txt').read_text().splitlines()
    assert gates==rows('gates')
    assert visits==rows('visits')
    assert collars==rows('collar')
    assert rows("runs")[-1]["cumulative"]=="924"
    print('Rebuilt the proof sources and checked traces, gates and trip records.',flush=True)
    if blank:
        with tempfile.TemporaryDirectory()as tmp:independent(Path(tmp),[typed(q)for q in cases])
        print('Replayed all blank starts and onset windows.',flush=True)
    if raw:
        assert [strings(z)for z in ledger1132.build(Path(raw),BASE,[(r['run'],r['mode'])for r in rows('runs')])]==rows('runs')
        assert [strings(z)for z in replicate1132.hits17(Path(raw),BASE)]==rows('shared-runs')
    assert sorted('replaying '+m for m in mods)==sorted((BASE/'kernel.txt').read_text().splitlines())
    print(len(fixed),'period-1132 orders,',len(cases)-924,'reference-seventeen witnesses and',len(mods),'kernel logs checked.')
def independent(tmp,rows,folder=BASE):
    for cc,std,file,exe in [("cc","c11","check_window.c","forward"),("c++","c++17","replay.cpp","replay")]:
        subprocess.run([cc,"-O3","-DWIDE_TAPE","-std="+std,ROOT/"tools"/file,"-o",tmp/exe],check=True)
    subprocess.run(["c++","-std=c++17","-O3",LIB/"usage.cpp","-o",tmp/"usage"],check=True)
    for q in read_rows(BASE/"competing.csv"):replay(typed(q),BASE/("Rival"+q["period"]),tmp)
    raw=subprocess.check_output([tmp/"usage"],input="".join(f"{r['rule']} {r['time']}\n" for r in rows),text=True)
    output=raw.split("end\n")
    assert output[-1]==""
    for r,response in zip(rows,output[:-1],strict=True):
        computed=prefix_table.one(r["n"],split(r),r["rule"],r["time"],r["source"],response)
        assert all(r[k]==v for k,v in computed.items())
        replay(r,folder/label(r),tmp)
    for n in (15,17):
        table=tmp/f"targets{n}.txt"
        table.write_text(targets.table(n))
        app=tmp/("sparse"+str(n))
        subprocess.run(["c++","-std=c++17","-O3",f"-DREF={n}",old.BASE/"edge.cpp","-o",app],check=True)
        for r in rows:
            if r["n"]!=n:continue
            data=subprocess.check_output([app,table,str(r["time"]+1)],
                input=r["rule"]+"\n",text=True,stderr=subprocess.DEVNULL)
            assert data.split()==["hit",r["rule"],*map(str,[r["time"],targets.splits(n).index(split(r)),r["x"],r["y"],r["heading"]])]

if __name__=="__main__":
    assert __debug__
    parser=argparse.ArgumentParser()
    parser.add_argument("--blank",action="store_true")
    parser.add_argument("--raw")
    parser.add_argument("--jobs",type=int,default=4)
    options=parser.parse_args()
    check(options.blank,options.raw,options.jobs)
