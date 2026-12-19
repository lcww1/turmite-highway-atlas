"""Check the seventeen-letter reference census and its compiled blank witnesses."""
from pathlib import Path
import argparse,subprocess,sys,tempfile
from collections import Counter
import verify_period732 as old
from verify_period732 import (ROOT,LIB,read_rows,name,split,strings,target,targets,prefix_table,
    record,window,replay,primitive,approach,boundary,collar,SID,exceptional)
BASE=ROOT/'data/family-24/period-1292'
sys.path.insert(0,str(BASE))
import widths17,proof1292,all1292,ledger1292,finish19,replicate1292,chain19,cut19,bits,parity,cube,rivals19,twins,classes
sys.path.insert(1,str(BASE.parent/"period-812"))
import tree812
from proof1292 import label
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


def cohorts(n,exe=None,raw=None):
    data=rows(f'groups{n}')
    ps=rows(f'pairs{n}')
    ws=rows(f'walks{n}')
    assert all(i==int(q['id']) for i,q in enumerate(data))
    assert len({r['rule'] for r in data})==len(data)
    assert [strings(z)for z in classes.components(n,data,ps,ws)]==rows(f'classes{n}')
    if raw and n==17:assert [strings(z) for z in twins.groups(Path(raw),n)]==data
    if exe:
        got,moves=twins.compare(data,exe/'twins')
        assert [strings(z)for z in got]==ps and [strings(z)for z in moves]==ws
        app=exe/f'pair{n}'
        subprocess.run(['c++','-O3','-std=c++17',f'-DREF={n}','-DLANES=8',BASE/'paired.cpp','-o',app],check=True)
        cap=max(int(q['time'])for q in data)+2
        output=subprocess.check_output([app,BASE/f'targets{n}.txt',str(cap+cap%2)],input=''.join(q['rule']+'\n'for q in data),text=True)
        assert output.splitlines()==['hit '+' '.join(q[k]for k in ('rule','time','phase','x','y','heading'))for q in data]

def trees(heavy,raw):
    import os
    jobs=[]
    prior=read_rows(BASE.parent/'period-1212'/'seventh.csv')
    roots={q['source'][5:]:target.prefix(19)+q['rule'][105:]for q in prior}
    assert len(roots)==len(rows('eighth'))==12
    assert {q['source'][5:]for q in rows('eighth')}==set(roots)
    for q in rows('eighth'):
        p=q['source'][5:]
        assert q['rule'].startswith(roots[p]) and (BASE/f'p{p}n').read_text().strip()==roots[p]
        for depth in ([21,24]if p in ('C','Cx1')else [21]):
            name=f'u{p}d{depth}'
            assert rows(name+'success')==[] and len(q['rule'])>len(roots[p])+depth
            assert all(r['period']=='1012'for r in rows(name+'out'))
            finish19.certify(BASE,BASE,p,depth,False)
            jobs.append((p,depth,name))
    selected={r['rule']for r,c in zip(rows('groups16'),rows('classes16'),strict=True) if c['one']=='4232'}
    assert len(selected)==14 and selected=={r['rule']for r in rows('group')}
    assert all((r['time'],r['order'])==('161204','1030')for r in rows('group'))
    box=cube.cube(rows("group")+rows("extra"))
    assert [strings(z)for z in box]==rows('cube')
    cube.check(box,rows('cube-pairs'),rows('cube-walks'))
    if not heavy:
        for n in (16,17):cohorts(n,None,raw)
        return
    here=Path.cwd()
    with tempfile.TemporaryDirectory()as tmp:
        wd=Path(tmp)/'work'
        wd.mkdir()
        for src,dest in [('tree','tree19'),('resolve','resolve'),('identify','identify'),('twins','twins')]:
            subprocess.run(['c++','-O3','-std=c++17','-DREF=19',BASE/(src+'.cpp'),'-o',wd/dest],check=True)
        pairs,walks=twins.compare(box,wd/'twins')
        assert [strings(z)for z in pairs]==rows('cube-pairs')
        assert [strings(z)for z in walks]==rows('cube-walks')
        for n in (16,17):cohorts(n,wd,raw)
        try:
            os.chdir(tmp)
            Path('targets19.txt').write_text(targets.table(19))
            for p,depth,name in jobs:
                finish19.certify(BASE,wd,p,depth,True)
                for suff in ('out','later','success'):
                    f=name+suff+'.csv'
                    assert (wd/f).read_bytes()==(BASE/f).read_bytes(),f
            assert [strings(q) for q in rivals19.build(BASE,wd/'identify')]==rows('competitors')
        finally:os.chdir(here)

def other(mods):
    def inspect(name,expected=None):
        assert name not in mods
        mods.add(name)
        audit(name,expected)
    assert [strings(q) for q in cut19.listcuts(BASE)]==rows('written')
    inspect('Hub')
    inspect('SevenBits',bits.source(BASE))
    inspect('ParityClass',parity.source(BASE))
    inspect('All1292',all1292.join(BASE))
    for q in rows('eighth'):inspect('Eight'+q['source'][5:],chain19.source(BASE,q))
    for key in cut19.labels:inspect('Cut19'+key,cut19.source(BASE,key))

def certificate(args):
    i,q,blank=args
    m,s=proof1292.script(q)
    audit(m,s)
    z=typed(q);w=z['rule'];t=z['time'];d=split(z)
    n=z['n'];j=targets.splits(n).index(d)
    assert z['order']==min(j,len(targets.splits(n))-1-j)
    assert z['certified_from']==t and z['length']==len(w) and primitive(w)==w
    assert z['shape_id']==SID and z['period']==80*n-68 and n in (16,17,19)
    if n==17:assert z['order']==i
    folder=BASE/m
    tr,u=record(z,folder/'trace.csv')
    assert window(z,folder,tr)==(z['path']-1,z['full']+3*z['period'])
    assert (u+u).find(exceptional(n,d)+exceptional(n,target.flip(n,d)))==(t-z['full'])%z['period']
    assert (folder/'plate.png').read_bytes().startswith(b'\x89PNG\r\n\x1a\n')
    if blank:tree812.recorded(q)
    if n!=17:return m,None
    return m,([strings(k)for k in approach.check_case(q)],strings(boundary.observe(q)),strings(collar.profile(q)))

def check(blank,raw,jobs):
    assert __debug__
    fixed=rows('fixed17');caps=rows('bounds')
    assert len(fixed)==1456==len({q['traversal_id']for q in fixed})
    for n in (16,17,19):assert (BASE/f'targets{n}.txt').read_text()==targets.table(n)
    assert [strings(r)for r in widths17.widths(BASE)]==rows('lengths')
    common=max(int(q['earliest_contiguous'])for q in rows('lengths'))
    bound=max(int(q['threshold'])for q in fixed)
    mods=set()
    other(mods)
    trees(blank,raw)
    for i,(q,b,r,s)in enumerate(zip(fixed,caps,rows('orders'),rows('sources'),strict=True)):
        assert r['blank']=='proved' and int(r['order'])==i==int(q['order'])==int(s['order'])
        assert split(r)==targets.splits(17)[i]
        assert tuple(int(r['partner_'+a])for a in 'abc')==target.flip(17,split(r))
        assert all(q[k]==v for k,v in b.items() if k!='B') and b['B']==q['threshold']
        assert (r['rule'],r['path'],r['proof_clock'])==(q['rule'],q['path'],q['time'])
        assert s['rule']==q['rule'] and target.cycle(s['source_word'],int(q['peak']))==target.cycle(q['rule'],int(q['peak']))
        for d in (split(r),target.flip(17,split(r))):
            assert target.lookup(17,d,len(q['rule']))==(q['rule'],int(q['time']),split(q))
            for k in {common,common+1,common+2,bound,bound+1,bound+9,*target.direct_lengths(17,d)}:
                a,t,phase=target.lookup(17,d,k)
                w=target.extend(a,k)
                assert len(w)==k and primitive(w)==w and phase==split(q) and int(q['time'])==t
                assert target.cycle(w,int(q['peak']))==target.cycle(q['rule'],int(q['peak']))
    print('Matched both phases of all 1456 orders and the short cyclic spellings.',flush=True)
    cases=fixed+rows("eighth")+rows("group")+rows("extra")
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
    assert len(mods)==len(cases)+4+len(rows("eighth"))+len(cut19.labels) and sorted(mods)==(BASE/'modules.txt').read_text().splitlines()
    assert gates==rows('gates')
    assert visits==rows('visits')
    assert collars==rows('collar')
    assert rows("runs")[-1]["cumulative"]=="1456"
    print('Rebuilt the proof sources and checked traces, gates and trip records.',flush=True)
    if blank:
        with tempfile.TemporaryDirectory()as tmp:independent(Path(tmp),[typed(q)for q in cases])
        print('Replayed all blank starts and onset windows.',flush=True)
    if raw:
        assert [strings(z)for z in ledger1292.build(Path(raw),BASE,[(r['run'],r['mode'])for r in rows('runs')])]==rows('runs')
        assert [strings(z)for z in replicate1292.shared(Path(raw),BASE)]==rows('shared-runs')
    assert sorted('replaying '+m for m in mods)==sorted((BASE/'kernel.txt').read_text().splitlines())
    print(len(fixed),'period-1292 orders,',len(cases)-1456,'additional witnesses and',len(mods),'kernel logs checked.')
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
    for n in (16,17,19):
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
