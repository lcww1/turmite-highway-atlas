"""Check the eleven-letter reference census and its compiled blank witnesses."""
from pathlib import Path
import argparse,subprocess,sys,tempfile
from collections import Counter
import verify_period732 as old
from verify_period732 import (ROOT,LIB,read_rows,name,split,strings,target,targets,prefix_table,
    record,window,replay,primitive,approach,boundary,collar,SID,exceptional)
BASE=ROOT/'data/family-24/period-812'
sys.path.insert(0,str(BASE))
import widths11,replicate812,proof812,all812,tree812,secondread
from proof812 import label

def rows(file):return read_rows(BASE/(file+'.csv'))
def typed(r):return {k:v if k in ('rule','source','shape_id','traversal_id')else int(v)for k,v in r.items()}
def audit(mod,expected=None):
    src=(BASE/(mod+'.lean')).read_text()
    if expected is not None:assert src==expected,mod
    assert not any(x in src for x in ('sorry','admit','axiom ','native_decide'))
    if mod=='NextFree':return
    log=' '.join((BASE/(mod+'.txt')).read_text().split())
    assert 'error:' not in log and 'sorry' not in log and 'warning:' not in log
    assert log.count('depends on axioms')==src.count('#print axioms')>0
    for a in log.split('depends on axioms: ')[1:]:
        assert a.startswith(('[propext, Classical.choice, Quot.sound]','[propext, Quot.sound]'))

def supply():
    tab=rows('supply')
    assert sum(int(q['records']) for q in tab)==1179071
    assert sum(int(q['records'])for q in tab if q['F']=='12')==7970
    for r in tab:
        c=dict(r,n=11,order=0)
        c.update(zip('abc',targets.splits(11)[int(r['index'])]))
        p=collar.profile(c)
        assert all(str(p[k])==r[k] for k in r if k.startswith(('F','G')))
        assert int(r['V_north'])==int(r['Gpre'])-int(r['Gsouth'])==int(r['J_EL'])+int(r['J_WR'])==9
        assert int(r['Feast'])==int(r['J_east'])+int(r['J_west'])
        assert int(r['G'])==10
    assert max(int(q['Feast'])for q in tab)==28
    runs=rows('runs')
    assert runs[0]['retained']=='21' and runs[-1]['cumulative']=='280'
    assert sum(int(q['trials']) for q in runs[1:])==157467319
    assert sum(int(q['retained']) for q in runs[1:])==3814766
    assert sum(int(q['new_records']) for q in runs)==1179071

def check(blank,raw):
    assert __debug__
    fixed=rows('fixed11');caps=rows('bounds');extras=rows('extras')
    assert len(fixed)==280==len({q['traversal_id']for q in fixed})
    assert len(extras)==2 and [r['order']for r in extras]==['179','208']
    assert (BASE/'targets11.txt').read_text()==targets.table(11)
    assert [strings(r)for r in widths11.widths(BASE)]==rows('lengths')
    mods={'CheckPrefix','NorthSupply','Junction','NextFree','SecondRead','SearchTree','TwoBranches','All812'}
    for m in ('CheckPrefix','NorthSupply','Junction','SearchTree','TwoBranches'):audit(m)
    audit('NextFree',secondread.checker(LIB).replace('count w','FreeTurn.count w').replace('[count,','[FreeTurn.count,').replace('(count symbol','(symbol'))
    audit('SecondRead',secondread.emit(LIB))
    audit('All812',all812.join(BASE))
    for n in range(7,65):
        for turn in 'LR':secondread.path(n,turn)
    for i,(q,b,r,s)in enumerate(zip(fixed,caps,rows('orders'),rows('sources'),strict=True)):
        assert r['blank']=='proved' and int(r['order'])==i==int(q['order'])==int(s['order'])
        assert split(r)==targets.splits(11)[i]
        assert tuple(int(r['partner_'+a])for a in 'abc')==target.flip(11,split(r))
        assert all(q[k]==v for k,v in b.items() if k!='B') and b['B']==q['threshold']
        assert (r['rule'],r['path'],r['proof_clock'])==(q['rule'],q['path'],q['time'])
        assert s['rule']==q['rule'] and target.cycle(s['source_word'],int(q['peak']))==target.cycle(q['rule'],int(q['peak']))
        for d in (split(r),target.flip(11,split(r))):
            assert target.lookup(11,d,len(q['rule']))==(q['rule'],int(q['time']),split(q))
            for k in {192,193,201,*target.direct_lengths(11,d)}:
                a,t,phase=target.lookup(11,d,k)
                w=target.extend(a,k)
                assert len(w)==k and primitive(w)==w and phase==split(q) and int(q['time'])==t
                assert target.cycle(w,int(q['peak']))==target.cycle(q['rule'],int(q['peak']))
    cases=fixed+extras
    for q in cases:
        m,s=proof812.script(q)
        assert m not in mods
        mods.add(m);audit(m,s)
        z=typed(q);w=z['rule'];t=z['time'];d=split(z)
        j=targets.splits(11).index(d)
        assert z['order']==min(j,559-j)
        assert z['certified_from']==t and z['length']==len(w) and primitive(w)==w
        assert z['shape_id']==SID and z['period']==812 and z['n']==11
        assert z['traversal_id']==fixed[z['order']]['traversal_id']
        folder=BASE/m
        tr,u=record(z,folder/'trace.csv')
        assert window(z,folder,tr)==(z['path']-1,z['full']+3*z['period'])
        assert (u+u).find(exceptional(11,d)+exceptional(11,target.flip(11,d)))==(t-z['full'])%z['period']
        assert (folder/'plate.png').read_bytes().startswith(b'\x89PNG\r\n\x1a\n')
        if blank:tree812.recorded(q)
    assert len(mods)==290 and sorted(mods)==(BASE/'modules.txt').read_text().splitlines()
    assert sorted('replaying '+m for m in mods)==sorted((BASE/'kernel.txt').read_text().splitlines())
    for group,key in [(fixed,''),(extras,'extras_')]:
        assert [strings(z)for q in group for z in approach.check_case(q)]==rows(key+'gates')
        assert [strings(boundary.observe(q))for q in group]==rows(key+'visits')
        assert [strings(collar.profile(q))for q in group]==rows(key+'collar')
    assert all(r['visits']=='121' for r in rows('visits'))
    assert [r['F'] for r in rows('extras_collar')]==['12','10']
    supply()
    if blank:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(4)as pool:
            assert [strings(x)for x in pool.map(tree812.check,range(5,17),[48]*12)]==rows('tree')
        with tempfile.TemporaryDirectory()as tmp:independent(Path(tmp),[typed(q)for q in cases])
    if raw:
        with tempfile.TemporaryDirectory()as tmp:replicate812.check(Path(raw),Path(tmp))
    print('280 orders, 282 blank rules, 290 kernel logs and 1,179,071 distinct approach records checked.')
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
    for n in (11,):
        app=tmp/("sparse"+str(n))
        subprocess.run(["c++","-std=c++17","-O3",f"-DREF={n}",old.BASE/"edge.cpp","-o",app],check=True)
        for r in rows:
            if r["n"]!=n:continue
            data=subprocess.check_output([app,BASE/f"targets{n}.txt",str(r["time"]+1)],
                input=r["rule"]+"\n",text=True,stderr=subprocess.DEVNULL)
            assert data.split()==["hit",r["rule"],*map(str,[r["time"],targets.splits(n).index(split(r)),r["x"],r["y"],r["heading"]])]

if __name__=="__main__":
    assert __debug__
    parser=argparse.ArgumentParser()
    parser.add_argument("--blank",action="store_true")
    parser.add_argument("--raw")
    options=parser.parse_args()
    check(options.blank,options.raw)
