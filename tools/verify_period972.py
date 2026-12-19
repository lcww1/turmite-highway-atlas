"""Check the thirteen-letter reference census and its compiled blank witnesses."""
from pathlib import Path
import argparse,subprocess,sys,tempfile
from collections import Counter
import verify_period732 as old
from verify_period732 import (ROOT,LIB,read_rows,name,split,strings,target,targets,prefix_table,
    record,window,replay,primitive,approach,boundary,collar,SID,exceptional)
BASE=ROOT/'data/family-24/period-972'
sys.path.insert(0,str(BASE))
import shortest,widths13,proof972,all972,shared4,ledger972,forks15
sys.path.insert(1,str(BASE.parent/"period-812"))
import tree812
from proof972 import label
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


def tree_check(heavy):
    sub=rows('depth28');late=rows('longer');locked=rows('locked')
    assert len(sub)==256
    root=rows('fourth')[0]['rule'][:239]
    assert len(root)==239 and root[87:]==read_rows(BASE.parent/'period-892'/'chain.csv')[0]['rule'][75:]
    winners=rows('branches')
    assert all(r['rule'].startswith(root) for r in winners)
    assert {q['rule'] for q in winners}=={s.split()[1] for s in (BASE/'wins.txt').read_text().splitlines()}
    seq=sorted([z['added']for z in locked]+[q['rule'][239:]for q in winners])
    assert all(not b.startswith(a)for a,b in zip(seq,seq[1:]))
    assert sum(2**(28-len(s))for s in seq)+sum(int(q['exhausted'])for q in sub+late)==2**28
    assert all(int(q['period'])!=1132 for q in locked)
    if heavy:
        with tempfile.TemporaryDirectory()as tmp:
            import os,shutil
            wd=Path(tmp);(wd/'work').mkdir()
            (wd/'work'/'p15').write_text(root+'\n')
            (wd/'targets15.txt').write_text(targets.table(15))
            for src,exe in [('tree','tree15'),('resolve','resolve')]:
                subprocess.run(['c++','-std=c++17','-O3','-DREF=15',BASE/(src+'.cpp'),'-o',wd/'work'/exe],check=True)
            subprocess.run([sys.executable,'-B',BASE/'forks15.py',BASE,wd],check=True,cwd=wd)
            for file in ('locked.csv','longer.csv','wins.txt'):
                assert (BASE/file).read_bytes()==(wd/file).read_bytes(),file

def check(blank,raw):
    assert __debug__
    fixed=rows('fixed13');caps=rows('bounds')
    assert len(fixed)==540==len({q['traversal_id']for q in fixed})
    assert (BASE/'targets13.txt').read_text()==targets.table(13)
    assert [strings(r)for r in widths13.widths(BASE)]==rows('lengths')
    bound=max(int(q['threshold'])for q in fixed)
    mods={'All972','Four','Short','Splice'}
    audit('Splice')
    audit('Short',shortest.source(BASE))
    audit('Four',shared4.source(BASE))
    audit('All972',all972.join(BASE))
    tree_check(blank)
    for i,(q,b,r,s)in enumerate(zip(fixed,caps,rows('orders'),rows('sources'),strict=True)):
        assert r['blank']=='proved' and int(r['order'])==i==int(q['order'])==int(s['order'])
        assert split(r)==targets.splits(13)[i]
        assert tuple(int(r['partner_'+a])for a in 'abc')==target.flip(13,split(r))
        assert all(q[k]==v for k,v in b.items() if k!='B') and b['B']==q['threshold']
        assert (r['rule'],r['path'],r['proof_clock'])==(q['rule'],q['path'],q['time'])
        assert s['rule']==q['rule'] and target.cycle(s['source_word'],int(q['peak']))==target.cycle(q['rule'],int(q['peak']))
        for d in (split(r),target.flip(13,split(r))):
            assert target.lookup(13,d,len(q['rule']))==(q['rule'],int(q['time']),split(q))
            for k in {336,337,bound,bound+1,bound+9,*target.direct_lengths(13,d)}:
                a,t,phase=target.lookup(13,d,k)
                w=target.extend(a,k)
                assert len(w)==k and primitive(w)==w and phase==split(q) and int(q['time'])==t
                assert target.cycle(w,int(q['peak']))==target.cycle(q['rule'],int(q['peak']))
    cases=fixed+rows("fourth")+rows("branches")
    for q in cases:
        m,s=proof972.script(q)
        assert m not in mods
        mods.add(m);audit(m,s)
        z=typed(q);w=z['rule'];t=z['time'];d=split(z)
        n=z['n'];j=targets.splits(n).index(d)
        assert z['order']==min(j,len(targets.splits(n))-1-j)
        assert z['certified_from']==t and z['length']==len(w) and primitive(w)==w
        assert z['shape_id']==SID and z['period']==80*n-68 and n in (13,15)
        if n==13:assert z['traversal_id']==fixed[z['order']]['traversal_id']
        folder=BASE/m
        tr,u=record(z,folder/'trace.csv')
        assert window(z,folder,tr)==(z['path']-1,z['full']+3*z['period'])
        assert (u+u).find(exceptional(n,d)+exceptional(n,target.flip(n,d)))==(t-z['full'])%z['period']
        assert (folder/'plate.png').read_bytes().startswith(b'\x89PNG\r\n\x1a\n')
        if blank:tree812.recorded(q)
    assert len(mods)==len(cases)+4 and sorted(mods)==(BASE/'modules.txt').read_text().splitlines()
    assert sorted('replaying '+m for m in mods)==sorted((BASE/'kernel.txt').read_text().splitlines())
    assert [strings(z)for q in fixed for z in approach.check_case(q)]==rows('gates')
    assert [strings(boundary.observe(q))for q in fixed]==rows('visits')
    assert [strings(collar.profile(q))for q in fixed]==rows('collar')
    assert rows("runs")[-1]["cumulative"]=="540"
    if blank:
        with tempfile.TemporaryDirectory()as tmp:independent(Path(tmp),[typed(q)for q in cases])
    if raw:
        assert [strings(z)for z in ledger972.build(Path(raw),BASE,(BASE/'batches.txt').read_text().split())]==rows('runs')
    print(len(fixed),'period-972 orders,',len(cases)-540,'fourth-reference witnesses and',len(mods),'kernel logs checked.')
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
    for n in (13,15):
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
    options=parser.parse_args()
    check(options.blank,options.raw)
