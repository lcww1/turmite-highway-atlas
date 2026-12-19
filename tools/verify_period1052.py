"""Check the fourteen-letter reference census and its compiled blank witnesses."""
from pathlib import Path
import argparse,subprocess,sys,tempfile
from collections import Counter
import verify_period732 as old
from verify_period732 import (ROOT,LIB,read_rows,name,split,strings,target,targets,prefix_table,
    record,window,replay,primitive,approach,boundary,collar,SID,exceptional)
BASE=ROOT/'data/family-24/period-1052'
sys.path.insert(0,str(BASE))
import widths14,proof1052,all1052,five,ledger1052,finish16,third,top,block,obstruct,replicate1052,twin,literal
sys.path.insert(1,str(BASE.parent/"period-812"))
import tree812
from proof1052 import label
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
    for q in rows('fifth'):
        size=int(q['parent']);d=26 if size==180 else 27
        word=q['rule']
        oldrow=read_rows(BASE.parent/'period-972'/('branches.csv'if size==180 else 'fourth.csv'))[0]
        assert word[93:93+size]==oldrow['rule'][87:]
        name=f't{size}d{d}'
        subset=rows(f'more{size}')+(rows('variant')if size==181 else [])
        assert {(r['rule'][93+size:],r['time'],r['x'],r['y'],r['heading'])for r in subset}=={(r['added'],r['entrance'],r['x'],r['y'],r['heading'])for r in rows(name+'success')}
        assert all(r['rule'].startswith(word[:93+size])for r in subset)
        assert min(len(r['rule'])-size-93 for r in subset)==25
        finish16.certify(BASE,BASE,size,d,False)
    v=rows('variant')[0]
    assert [r['rule']for r in rows('wrap')]==[v['rule'][:k]for k in range(293,301)]
    assert all(target.cycle(r['rule'],300)==v['rule']and primitive(r['rule'])==r['rule']for r in rows('wrap'))
    assert not any(target.cycle(v['rule'][:i],300)==v['rule']for i in range(1,293))
    if heavy:
        here=Path.cwd()
        with tempfile.TemporaryDirectory()as tmp:
            try:
                os.chdir(tmp);wd=Path('work');wd.mkdir()
                Path('targets16.txt').write_text(targets.table(16))
                for f,g in [('tree','tree16'),('resolve','resolve')]:
                    subprocess.run(['c++','-O3','-std=c++17','-DREF=16',BASE/(f+'.cpp'),'-o',wd/g],check=True)
                for size,d in [(180,26),(181,27)]:
                    finish16.certify(BASE,wd,size,d,True)
                    for suff in ('later','out','success'):
                        f=f't{size}d{d}{suff}.csv'
                        assert (wd/f).read_bytes()==(BASE/f).read_bytes()
                for r in rows("obstructions"):
                    answer=subprocess.check_output([wd/'resolve','600000'],input=r['rule']+'\n',text=True).split()
                    assert answer[:3]==['locked',r['rule'],r['period']] and answer[-1]==r['full']
            finally:os.chdir(here)

def other(mods):
    def inspect(name,expected=None):
        assert name not in mods
        mods.add(name);audit(name,expected)
    inspect('All1052',all1052.join(BASE))
    inspect('Shield')
    inspect('Twin',twin.twin(BASE))
    inspect('Competing',literal.source(BASE))
    for q,snap in zip(rows("competing"),rows("obstructions"),strict=True):
        z=typed(q)
        assert q["rule"]==snap["rule"] and q["full"]==snap["full"] and q["time"]==snap["T"]
        assert primitive(z["rule"])==z["rule"]
        folder=BASE/("Block"+q["period"])
        trace,_=record(z,folder/"trace.csv")
        assert window(z,folder,trace)==(z["path"]-1,z["full"]+3*z["period"])
        assert (ROOT/"shapes"/(z['shape_id'][:20]+'.html')).is_file()
        assert (folder/'plate.png').read_bytes().startswith(b'\x89PNG')
    inspect('Third',third.generate(BASE))
    for q in rows('fifth'):
        p=int(q['parent'])
        inspect(f'Five{p}',five.source(BASE,q))
        inspect(f'Top{p}',top.top(BASE,p))
    for q in rows('obstructions'):
        p=int(q['period'])
        inspect('Snap'+str(p),obstruct.make(q['rule'],int(q['T']),p))
        inspect('Block'+str(p),block.source(BASE,q))



def check(blank,raw):
    assert __debug__
    fixed=rows('fixed14');caps=rows('bounds')
    assert len(fixed)==715==len({q['traversal_id']for q in fixed})
    assert (BASE/'targets14.txt').read_text()==targets.table(14)
    assert [strings(r)for r in widths14.widths(BASE)]==rows('lengths')
    bound=max(int(q['threshold'])for q in fixed)
    mods=set()
    other(mods)
    trees(blank)
    for i,(q,b,r,s)in enumerate(zip(fixed,caps,rows('orders'),rows('sources'),strict=True)):
        assert r['blank']=='proved' and int(r['order'])==i==int(q['order'])==int(s['order'])
        assert split(r)==targets.splits(14)[i]
        assert tuple(int(r['partner_'+a])for a in 'abc')==target.flip(14,split(r))
        assert all(q[k]==v for k,v in b.items() if k!='B') and b['B']==q['threshold']
        assert (r['rule'],r['path'],r['proof_clock'])==(q['rule'],q['path'],q['time'])
        assert s['rule']==q['rule'] and target.cycle(s['source_word'],int(q['peak']))==target.cycle(q['rule'],int(q['peak']))
        for d in (split(r),target.flip(14,split(r))):
            assert target.lookup(14,d,len(q['rule']))==(q['rule'],int(q['time']),split(q))
            for k in {335,336,337,bound,bound+1,bound+9,*target.direct_lengths(14,d)}:
                a,t,phase=target.lookup(14,d,k)
                w=target.extend(a,k)
                assert len(w)==k and primitive(w)==w and phase==split(q) and int(q['time'])==t
                assert target.cycle(w,int(q['peak']))==target.cycle(q['rule'],int(q['peak']))
    print('Matched both phases of all 715 orders and the short cyclic spellings.',flush=True)
    cases=fixed+rows("fifth")+rows("variant")+rows("more180")+rows("more181")
    for q in cases:
        m,s=proof1052.script(q)
        assert m not in mods
        mods.add(m);audit(m,s)
        z=typed(q);w=z['rule'];t=z['time'];d=split(z)
        n=z['n'];j=targets.splits(n).index(d)
        assert z['order']==min(j,len(targets.splits(n))-1-j)
        assert z['certified_from']==t and z['length']==len(w) and primitive(w)==w
        assert z['shape_id']==SID and z['period']==80*n-68 and n in (14,16)
        if n==14:assert z['traversal_id']==fixed[z['order']]['traversal_id']
        folder=BASE/m
        tr,u=record(z,folder/'trace.csv')
        assert window(z,folder,tr)==(z['path']-1,z['full']+3*z['period'])
        assert (u+u).find(exceptional(n,d)+exceptional(n,target.flip(n,d)))==(t-z['full'])%z['period']
        assert (folder/'plate.png').read_bytes().startswith(b'\x89PNG\r\n\x1a\n')
        if blank:tree812.recorded(q)
    assert len(mods)==len(cases)+15 and sorted(mods)==(BASE/'modules.txt').read_text().splitlines()
    assert [strings(z)for q in fixed for z in approach.check_case(q)]==rows('gates')
    assert [strings(boundary.observe(q))for q in fixed]==rows('visits')
    assert [strings(collar.profile(q))for q in fixed]==rows('collar')
    assert rows("runs")[-1]["cumulative"]=="715"
    print('Rebuilt the proof sources and checked traces, gates and trip records.',flush=True)
    if blank:
        with tempfile.TemporaryDirectory()as tmp:independent(Path(tmp),[typed(q)for q in cases])
        print('Replayed all blank starts and onset windows.',flush=True)
    if raw:
        assert [strings(z)for z in ledger1052.build(Path(raw),BASE,[(r['run'],r['mode'])for r in rows('runs')])]==rows('runs')
        assert [strings(z)for z in replicate1052.hits16(Path(raw),BASE)]==rows('shared-runs')
    assert sorted('replaying '+m for m in mods)==sorted((BASE/'kernel.txt').read_text().splitlines())
    print(len(fixed),'period-1052 orders,',len(cases)-715,'reference-sixteen witnesses and',len(mods),'kernel logs checked.')
def independent(tmp,rows,folder=BASE):
    for cc,std,file,exe in [("cc","c11","check_window.c","forward"),("c++","c++17","replay.cpp","replay")]:
        subprocess.run([cc,"-O3","-DWIDE_TAPE","-std="+std,ROOT/"tools"/file,"-o",tmp/exe],check=True)
    subprocess.run(["c++","-std=c++17","-O3",LIB/"usage.cpp","-o",tmp/"usage"],check=True)
    for q in read_rows(BASE/"competing.csv"):replay(typed(q),BASE/("Block"+q["period"]),tmp)
    raw=subprocess.check_output([tmp/"usage"],input="".join(f"{r['rule']} {r['time']}\n" for r in rows),text=True)
    output=raw.split("end\n")
    assert output[-1]==""
    for r,response in zip(rows,output[:-1],strict=True):
        computed=prefix_table.one(r["n"],split(r),r["rule"],r["time"],r["source"],response)
        assert all(r[k]==v for k,v in computed.items())
        replay(r,folder/label(r),tmp)
    for n in (14,16):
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
