"""Resolve the reference-seventeen continuation trees, including deadline branches."""
import csv,sys,itertools,subprocess
from pathlib import Path
from collections import Counter
def read(file):
    with file.open()as f:return list(csv.DictReader(f))
def save(file,cols,rows):
    with file.open('w')as f:
        c=csv.writer(f,lineterminator='\n')
        c.writerow(cols.split());c.writerows(rows)
def run(cmd,li):
    if len(li)>256:
        from concurrent.futures import ThreadPoolExecutor
        from os import environ
        with ThreadPoolExecutor(int(environ.get('ATLAS_JOBS',4))) as pool:
            return [v for group in pool.map(lambda i:run(cmd,li[i:i+256]),range(0,len(li),256)) for v in group]
    return subprocess.check_output(cmd,text=True,input=''.join(q+'\n'for q in li)).splitlines()if li else []
def mass(li,depth):
    assert all(0<len(q)<=depth for q in li)
    v=sorted(li)
    assert all(not b.startswith(a) for a,b in zip(v,v[1:]))
    return sum(1<<(depth-len(q))for q in v)
def certify(src,dst,parent,depth,heavy):
    name=f't{parent}d{depth}'
    if (src/'sixth.csv').exists():base=next(q for q in read(src/'sixth.csv')if q['source']=='start'+parent)['rule'][:(304 if parent=='A' else 305)]
    else:base=(src/f'p{parent}').read_text().strip()
    width=len(base)
    def tail(s):
        assert s.startswith(base)
        return s[width:]
    table=read(src/(name+'.csv'));entries=(src/(name+'.txt')).read_text().splitlines()
    assert [r['added'] for r in table]==[''.join(v)for v in itertools.product('LR',repeat=7)]
    pending=[s.split()[1]for s in entries if s.startswith('pending ')]
    hit=[s for s in entries if s.startswith('hit ')]
    exhausted=0
    def count(row,terms):
        nonlocal exhausted
        more=[tail(z.split()[1]) for z in terms]
        a,b,c=map(int,(row['exhausted'],row['deadline'],row['hits']))
        assert c==sum(z.startswith("hit ")for z in terms)
        assert b+c==len(terms) and int(row['nodes'])==2*(a+b+c)-1
        assert a+mass(more,depth)==1<<(depth-len(row['added']))
        exhausted+=a
    for row in table:
        q=base+row['added']
        count(row,[z for z in entries if z.split()[1].startswith(q)])
    out=dst/(name+'out.csv')
    if heavy:
        leaf=[];other=[]
        def revisit(words,clock):
            result=run(['work/resolve',str(clock)],words)
            # Batch the scalar restarts by remaining depth. Preserve prefix order.
            stop=min(3000000,2*clock)
            resumed={}
            groups={}
            for w,line in zip(words,result,strict=True):
                if line.startswith('open '):
                    assert clock<3000000
                    groups.setdefault(depth-len(tail(w)),[]).append(w)
            for k,group in groups.items():
                part=[]
                for z in run(['work/tree17','targets17.txt',str(stop),str(k)],group):
                    part.append(z)
                    if z.startswith('tree '):
                        head=z.split()[1]
                        assert head not in resumed
                        resumed[head]=part
                        part=[]
                assert not part
            for w,line in zip(words,result,strict=True):
                tag,u,*details=line.split()
                assert w==u
                if tag=='locked':
                    assert details[0]!='1292'
                    leaf.append([tail(u),*details]);continue
                assert tag=='open' and clock<3000000
                *li,end=resumed.pop(w)
                tag,head,n,a,b,c,t,m=end.split()
                assert head==w and tag=='tree'
                count(dict(added=tail(w),nodes=n,exhausted=a,deadline=b,hits=c),li)
                other.append([tail(w),stop,n,a,b,c,t,m])
                hit.extend(s for s in li if s.startswith('hit '))
                revisit([z.split()[1]for z in li if z.startswith('pending ')],stop)
            assert not resumed
        revisit(pending,600000)
        save(out,'added period dx dy path pose full',leaf)
        save(dst/(name+'later.csv'),'added clock nodes exhausted deadline hits last steps',other)
        save(dst/(name+'success.csv'),'added entrance phase x y heading',[[tail(z.split()[1]),*z.split()[2:]]for z in hit])
    else:
        exhausted+=sum(int(r['exhausted'])for r in read(src/(name+'later.csv')))
    win=read(dst/(name+'success.csv'));locked=read(out)
    choices=mass([r['added']for r in win+locked],depth)
    assert choices+exhausted==1<<depth
    allowed=mass([r['added']for r in win],depth)
    print(name,'exhausted',exhausted,'target',len(win),allowed,'other',len(locked),choices-allowed,Counter(r['period']for r in locked),flush=True)
if __name__=='__main__':certify(Path('work'),Path('work/site'),sys.argv[1],int(sys.argv[2]),True)
