"""Check the twelve-letter reference census and its compiled blank witnesses."""
from pathlib import Path
import argparse,subprocess,sys,tempfile
from collections import Counter
import verify_period732 as old
from verify_period732 import (ROOT,LIB,read_rows,name,split,strings,target,targets,prefix_table,
    record,window,replay,primitive,approach,boundary,collar,SID,exceptional)
BASE=ROOT/'data/family-24/period-892'
sys.path.insert(0,str(BASE))
import widths12,replicate892,proof892,all892,transfer,clocks,cutoff,shared
sys.path.insert(1,str(BASE.parent/"period-812"))
import tree812
from proof892 import label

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

def supply():
    tab=rows('supply')
    assert sum(int(q['records']) for q in tab)==907235
    assert sum(int(q['records'])for q in tab if q['F']=='13')==1
    for r in tab:
        c=dict(r,n=12,order=0)
        c.update(zip('abc',targets.splits(12)[int(r['index'])]))
        p=collar.profile(c)
        assert all(str(p[k])==r[k] for k in r if k.startswith(('F','G')))
        assert int(r['V_north'])==int(r['Gpre'])-int(r['Gsouth'])==int(r['J_EL'])+int(r['J_WR'])==10
        assert int(r['Feast'])==int(r['J_east'])+int(r['J_west'])
        assert int(r['G'])==11
    assert max(int(q['Feast'])for q in tab)==26
    runs=rows('runs')
    assert runs[0]['retained']=='11' and runs[-1]['cumulative']=='396'
    assert sum(int(q['trials']) for q in runs[1:])==180765184
    assert sum(int(q['retained']) for q in runs[1:])==2615048
    assert sum(int(q['new_records']) for q in runs)==907235

def check(blank,raw):
    assert __debug__
    fixed=rows('fixed12');caps=rows('bounds');extras=rows('extras')
    assert len(fixed)==396==len({q['traversal_id']for q in fixed})
    assert len(extras)==1 and extras[0]['order']=='65'
    assert (BASE/'targets12.txt').read_text()==targets.table(12)
    assert [strings(r)for r in widths12.widths(BASE)]==rows('lengths')
    mods={'CheckPrefix','FreeRanks','Indexed','Square','LeftRun','All892','Shared','Cutoff'}
    for m in ('CheckPrefix','FreeRanks','Indexed','Square','LeftRun'):audit(m)
    audit('Cutoff',cutoff.source())
    audit('Shared',shared.source(BASE))
    audit('All892',all892.join(BASE))
    data=rows('clocks')
    assert len(data)==31
    plans=list(clocks.allplans())
    for z,q in zip(data[3:],plans,strict=True):
        mod='Read'+q['bits']
        mods.add(mod)
        assert z==strings({k:v for k,v in q.items() if k!='ops'})
        audit(mod,clocks.emit(q))
    for q in data:
        for n in {int(q['base']),12,23}:
            (t,p,h),_=clocks.paths(n,q['bits'])
            assert t==int(q['slope'])*n-int(q['subtract'])
            assert p==complex(int(q['x']),int(q['y'])) and h==dict(north=1j,east=1,south=-1j,west=-1)[q['heading']]
    for n in (7,8,12,18,32,65):
        for i in (0,1,n-3):
            assert clocks.paths(n,'L'*(2+i))[0]==(540*n-303+4*i,-1-2j,-1)
    for i,(q,b,r,s)in enumerate(zip(fixed,caps,rows('orders'),rows('sources'),strict=True)):
        assert r['blank']=='proved' and int(r['order'])==i==int(q['order'])==int(s['order'])
        assert split(r)==targets.splits(12)[i]
        assert tuple(int(r['partner_'+a])for a in 'abc')==target.flip(12,split(r))
        assert all(q[k]==v for k,v in b.items() if k!='B') and b['B']==q['threshold']
        assert (r['rule'],r['path'],r['proof_clock'])==(q['rule'],q['path'],q['time'])
        assert s['rule']==q['rule'] and target.cycle(s['source_word'],int(q['peak']))==target.cycle(q['rule'],int(q['peak']))
        for d in (split(r),target.flip(12,split(r))):
            assert target.lookup(12,d,len(q['rule']))==(q['rule'],int(q['time']),split(q))
            for k in {216,217,225,*target.direct_lengths(12,d)}:
                a,t,phase=target.lookup(12,d,k)
                w=target.extend(a,k)
                assert len(w)==k and primitive(w)==w and phase==split(q) and int(q['time'])==t
                assert target.cycle(w,int(q['peak']))==target.cycle(q['rule'],int(q['peak']))
    more=rows('extend')+rows('chain')
    assert len(more)==8
    for r in more:
        n=int(r['n'])
        suffix=r['rule'][6*n-3:]
        assert suffix.startswith(rows('lengths')[int(r['parent'])]['prefix'][69:])
    cases=fixed+extras+more
    for q in cases:
        m,s=proof892.script(q)
        assert m not in mods
        mods.add(m);audit(m,s)
        z=typed(q);w=z['rule'];t=z['time'];d=split(z)
        n=z['n'];j=targets.splits(n).index(d)
        assert z['order']==min(j,len(targets.splits(n))-1-j)
        assert z['certified_from']==t and z['length']==len(w) and primitive(w)==w
        assert z['shape_id']==SID and z['period']==80*n-68 and n in (12,13,14)
        if n==12:assert z['traversal_id']==fixed[z['order']]['traversal_id']
        folder=BASE/m
        tr,u=record(z,folder/'trace.csv')
        assert window(z,folder,tr)==(z['path']-1,z['full']+3*z['period'])
        assert (u+u).find(exceptional(n,d)+exceptional(n,target.flip(n,d)))==(t-z['full'])%z['period']
        assert (folder/'plate.png').read_bytes().startswith(b'\x89PNG\r\n\x1a\n')
        if blank:tree812.recorded(q)
    assert len(mods)==441 and sorted(mods)==(BASE/'modules.txt').read_text().splitlines()
    assert sorted('replaying '+m for m in mods)==sorted((BASE/'kernel.txt').read_text().splitlines())
    for group,key in [(fixed,''),(extras,'extras_')]:
        assert [strings(z)for q in group for z in approach.check_case(q)]==rows(key+'gates')
        assert [strings(boundary.observe(q))for q in group]==rows(key+'visits')
        assert [strings(collar.profile(q))for q in group]==rows(key+'collar')
    assert all(r['visits']=='133' for r in rows('visits'))
    assert rows('extras_collar')[0]['F']=='13'
    supply()
    if blank:
        assert [strings(z)for z in transfer.experiment(fixed)]==rows('transfer')
        with tempfile.TemporaryDirectory()as tmp:independent(Path(tmp),[typed(q)for q in cases])
    if raw:
        with tempfile.TemporaryDirectory()as tmp:replicate892.check(Path(raw),Path(tmp))
    print('396 orders, 397 period-892 witnesses, eight extensions, 441 kernel logs and 907,235 distinct approach records checked.')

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
    for n in (12,13,14):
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
