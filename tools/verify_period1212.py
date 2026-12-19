"""Check the sixteen-letter reference census and its compiled blank witnesses."""
from pathlib import Path
import argparse,subprocess,sys,tempfile
from collections import Counter
import verify_period732 as old
from verify_period732 import (ROOT,LIB,read_rows,name,split,strings,target,targets,prefix_table,
    record,window,replay,primitive,approach,boundary,collar,SID,exceptional)
BASE=ROOT/'data/family-24/period-1212'
sys.path.insert(0,str(BASE))
import widths16,proof1212,all1212,ledger1212,finish17,finish18,replicate1212,chain18,shortA,written,pairproof,rivals18,foldtree,filter17,near
sys.path.insert(1,str(BASE.parent/"period-812"))
import tree812
from proof1212 import label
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
    import os,shutil
    jobs=[]
    previous=BASE.parent/'period-1132'
    roots={r['source'][5:]:r['rule'][99:] for t in ['sixth','extra'] for r in read_rows(previous/(t+'.csv'))}
    a=(BASE/'pA').read_text().strip()
    assert a==read_rows(previous/'sixth.csv')[0]['rule'][:304] and len(a)==304
    filter17.check(target,targets)
    depths=replicate1212.depths(BASE)
    assert depths==list(range(27,depths[-1]+1))
    def compare(witness,success,k):
        def signature(r):
            return (r['rule'][k:],r['time'],str(targets.splits(int(r['n'])).index(split(r))),r['x'],r['y'],r['heading'])
        assert sorted(map(signature,witness))==sorted(tuple(r[x]for x in 'added entrance phase x y heading'.split())for r in success)
    for d in depths:
        name=f'tAd{d}'
        jobs.append((finish17,'A',d,name))
        # A longer branch cannot change a terminal event that used no new letter.
        earlier=previous if d==27 else BASE
        before=f'tAd{d-1}'
        closed=(BASE/(name+'.txt')).read_text().splitlines()
        expected=(earlier/(before+'.txt')).read_text().splitlines()
        assert sorted(z for z in closed if len(z.split()[1])<304+d)==sorted(expected)
        locks=rows(name+'out')
        old_locks=read_rows(earlier/(before+'out.csv'))
        assert [q for q in locks if len(q['added'])<d]==old_locks
        assert all(q['period']=='900'for q in rows(name+'out'))
        compare(rows('minimum') if d==depths[-1] else [],rows(name+'success'),304)
    assert rows('minimum')
    for q in rows('minimum'):
        assert q['rule'].startswith(a) and len(q['rule'])==304+depths[-1]
        roots[q['source'][5:]]=q['rule'][99:]
    for q in rows('seventh'):
        key=q['source'][5:].split('x')[0]
        assert q['rule'].startswith(target.prefix(18)+roots[key])
    for key in replicate1212.PARENTS+[p for p in roots if p.startswith('Min') and (BASE/f'u{p}d21.csv').exists()]:
        name=f'u{key}d21'
        group=[r for r in rows('seventh') if r['source'][5:].split('x')[0]==key]
        k=105+len(roots[key])
        assert group and k==(310+depths[-1] if key.startswith('Min')else 345 if key=='A'else 337)
        compare([r for r in group if len(r['rule'])<=k+21],rows(name+'success'),k)
        assert all(q['period']=='956'for q in rows(name+'out'))
        jobs.append((finish18,key,21,name))
    for lib,key,d,name in jobs:lib.certify(BASE,BASE,key,d,False)
    if not heavy:return
    later={r['added'] for r in rows('tAd29later')}
    for r in rows('transients'):
        assert r['added'] in later
        assert strings(near.explain(a+r['added'],*(int(r[x])for x in ['apparent','full','clock'])))==r
    here=Path.cwd()
    with tempfile.TemporaryDirectory() as tmp:
        try:
            os.chdir(tmp)
            wd=Path('work')
            wd.mkdir()
            shutil.copyfile(BASE/'pA',wd/'pA')
            for n in [17,18]:Path(f'targets{n}.txt').write_text(targets.table(n))
            for n,f,g in [(17,'tree','tree17'),(18,'tree','tree18'),(18,'resolve','resolve'),(18,'identify','identify')]:
                subprocess.run(['c++','-O3','-std=c++17',f'-DREF={n}',BASE/(f+'.cpp'),'-o',wd/g],check=True)
            for file in sorted(BASE.glob('F*.out')):
                d=int(file.stem[1:])
                src=previous if d==26 else BASE
                got=foldtree.recover(file,wd,d,18 if d==26 else 20,wd/'tree17','targets17.txt')
                assert sorted(got)==sorted((src/f'tAd{d}.txt').read_text().splitlines())
            for lib,key,d,name in jobs:
                lib.certify(BASE,wd,key,d,True)
                for suff in ('later','out','success'):
                    f=name+suff+'.csv'
                    assert (wd/f).read_bytes()==(BASE/f).read_bytes(),f
            assert [strings(q) for q in rivals18.build(BASE,wd/'identify')]==rows('competitors')
            assert [strings(q) for q in rivals18.classify_a(BASE,wd/'identify')]==rows('competingA')
        finally:os.chdir(here)

def other(mods):
    def inspect(name,expected=None):
        assert name not in mods
        mods.add(name)
        audit(name,expected)
    assert [strings(q) for q in written.listcuts(BASE)]==rows('written')
    inspect('Exchange')
    inspect('TwoWalks',pairproof.generate(BASE))
    inspect('WrittenCx1',written.source(BASE,'Cx1'))
    inspect('All1212',all1212.join(BASE))
    for q in rows('seventh'):
        inspect('Seven'+q['source'][5:],chain18.source(BASE,q))
    for q in rows('minimum'):
        inspect('Six'+q['source'][5:],shortA.source(BASE,q))

def certificate(args):
    i,q,blank=args
    m,s=proof1212.script(q)
    audit(m,s)
    z=typed(q);w=z['rule'];t=z['time'];d=split(z)
    n=z['n'];j=targets.splits(n).index(d)
    assert z['order']==min(j,len(targets.splits(n))-1-j)
    assert z['certified_from']==t and z['length']==len(w) and primitive(w)==w
    assert z['shape_id']==SID and z['period']==80*n-68 and n in (16,17,18)
    if n==16:assert z['order']==i
    folder=BASE/m
    tr,u=record(z,folder/'trace.csv')
    assert window(z,folder,tr)==(z['path']-1,z['full']+3*z['period'])
    assert (u+u).find(exceptional(n,d)+exceptional(n,target.flip(n,d)))==(t-z['full'])%z['period']
    assert (folder/'plate.png').read_bytes().startswith(b'\x89PNG\r\n\x1a\n')
    if blank:tree812.recorded(q)
    if n!=16:return m,None
    return m,([strings(k)for k in approach.check_case(q)],strings(boundary.observe(q)),strings(collar.profile(q)))

def check(blank,raw,jobs):
    assert __debug__
    fixed=rows('fixed16');caps=rows('bounds')
    assert len(fixed)==1170==len({q['traversal_id']for q in fixed})
    for n in (16,17,18):assert (BASE/f'targets{n}.txt').read_text()==targets.table(n)
    assert [strings(r)for r in widths16.widths(BASE)]==rows('lengths')
    bound=max(int(q['threshold'])for q in fixed)
    mods=set()
    other(mods)
    trees(blank)
    for i,(q,b,r,s)in enumerate(zip(fixed,caps,rows('orders'),rows('sources'),strict=True)):
        assert r['blank']=='proved' and int(r['order'])==i==int(q['order'])==int(s['order'])
        assert split(r)==targets.splits(16)[i]
        assert tuple(int(r['partner_'+a])for a in 'abc')==target.flip(16,split(r))
        assert all(q[k]==v for k,v in b.items() if k!='B') and b['B']==q['threshold']
        assert (r['rule'],r['path'],r['proof_clock'])==(q['rule'],q['path'],q['time'])
        assert s['rule']==q['rule'] and target.cycle(s['source_word'],int(q['peak']))==target.cycle(q['rule'],int(q['peak']))
        for d in (split(r),target.flip(16,split(r))):
            assert target.lookup(16,d,len(q['rule']))==(q['rule'],int(q['time']),split(q))
            for k in {399,400,401,bound,bound+1,bound+9,*target.direct_lengths(16,d)}:
                a,t,phase=target.lookup(16,d,k)
                w=target.extend(a,k)
                assert len(w)==k and primitive(w)==w and phase==split(q) and int(q['time'])==t
                assert target.cycle(w,int(q['peak']))==target.cycle(q['rule'],int(q['peak']))
    print('Matched both phases of all 1170 orders and the short cyclic spellings.',flush=True)
    cases=fixed+rows("seventh")+rows("minimum")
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
    assert len(mods)==len(cases)+4+len(rows("seventh"))+len(rows("minimum")) and sorted(mods)==(BASE/'modules.txt').read_text().splitlines()
    assert gates==rows('gates')
    assert visits==rows('visits')
    assert collars==rows('collar')
    assert rows("runs")[-1]["cumulative"]=="1170"
    print('Rebuilt the proof sources and checked traces, gates and trip records.',flush=True)
    if blank:
        with tempfile.TemporaryDirectory()as tmp:independent(Path(tmp),[typed(q)for q in cases])
        print('Replayed all blank starts and onset windows.',flush=True)
    if raw:
        assert [strings(z)for z in ledger1212.build(Path(raw),BASE,[(r['run'],r['mode'])for r in rows('runs')])]==rows('runs')
        assert [strings(z)for z in replicate1212.shared(Path(raw),BASE)]==rows('shared-runs')
    assert sorted('replaying '+m for m in mods)==sorted((BASE/'kernel.txt').read_text().splitlines())
    print(len(fixed),'period-1212 orders,',len(cases)-1170,'shared witnesses and',len(mods),'kernel logs checked.')
def independent(tmp,rows,folder=BASE):
    for cc,std,file,exe in [("cc","c11","check_window.c","forward"),("c++","c++17","replay.cpp","replay")]:
        subprocess.run([cc,"-O3","-DWIDE_TAPE","-std="+std,ROOT/"tools"/file,"-o",tmp/exe],check=True)
    subprocess.run(["c++","-std=c++17","-O3",LIB/"usage.cpp","-o",tmp/"usage"],check=True)
    raw=subprocess.check_output([tmp/"usage"],input="".join(f"{r['rule']} {r['time']}\n" for r in rows),text=True)
    output=raw.split("end\n")
    assert output[-1]==""
    for r,response in zip(rows,output[:-1],strict=True):
        computed=prefix_table.one(r["n"],split(r),r["rule"],r["time"],r["source"],response)
        assert all(r[k]==v for k,v in computed.items())
        replay(r,folder/label(r),tmp)
    for n in (16,17,18):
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
