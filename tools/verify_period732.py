"""Check the period-732 records, exterior counts and controlled returns."""
import argparse,subprocess,sys,tempfile
from collections import Counter
from pathlib import Path
from verify_extensions import record,replay,window,ROOT,shape_word,digest
from verify_shapes import read_rows
from verify_family24 import SID
from verify_exceptions import exceptional
from shape_geometry import primitive
BASE=ROOT/"data/family-24/period-732"
PREV=BASE.parent/"period-572"
LIB=BASE.parent/"realisation"
sys.path[:0]=[str(BASE),str(BASE.parent/"period-652"),str(PREV),str(LIB),str(BASE.parent/"period-492")]
import target,approach,targets,boundary,prefix_table,itinerary,proof492,returns,collar
import replicate

def strings(r):
    return {k:str(v) for k,v in r.items()}

def name(r):
    return f"Small{r['length']}x{r['path']}"

def split(r):
    return tuple(int(r[k]) for k in "abc")

def verify_module(mod,source,theorems,ns=None):
    s=(BASE/(mod+".lean")).read_text()
    if source is not None:assert source==s
    assert not any(k in s for k in ("sorry","admit","native_decide","axiom "))
    note=" ".join((BASE/(mod+".txt")).read_text().split())
    assert not any(k in note for k in ("error:","sorry","sorryAx"))
    for th in theorems:
        deps="[propext, Quot.sound]" if th=="primitive" or mod=="Inventory" else "[propext, Classical.choice, Quot.sound]"
        assert f"'{ns or mod}.{th}' depends on axioms: {deps}" in note,(mod,th)

def search(raw):
    plans=read_rows(BASE/"plans.csv")
    if raw:
        repeat=Path(raw)
        for f in ("proposals.csv","filters.csv","screen.csv"):
            assert (repeat/f).read_bytes()==(BASE/f).read_bytes()
    assert (BASE/"targets10.txt").read_text()==targets.table(10)
    screens=read_rows(BASE/"screen.csv")
    filters=read_rows(BASE/"filters.csv")
    hits=read_rows(BASE/"proposals.csv")
    words=set()
    totals=Counter()
    for p,r,u in zip(plans,screens,filters,strict=True):
        assert all(r[k]==v for k,v in p.items()) and p["name"]==u["name"]
        start,end=map(int,(r["first_index"],r["stop_index"]))
        assert end-start==int(u["population"])
        if r["mode"]=="metal":
            assert int(r["words"])==sum(int(u[k]) for k in ("candidates","grid","count_limit"))
            assert len(bytes.fromhex(u["marks_sha256"]))==32
        else:assert 0<=end-start-int(r["words"])<=1
        assert r["edge_exits"]==u["cpu_edges"]
        assert len(bytes.fromhex(r["edge_hash"]))==len(bytes.fromhex(r["batch_hash"]))==32
        ids=set()
        for q in hits:
            if q["scan"]!=p["name"]:continue
            w=q["rule"]
            n=int(r["n"])
            assert w not in ids and w.startswith(target.prefix(n))
            assert primitive(w)==w and len(w)==int(r["min_letters"])==int(r["max_letters"])
            if p["mode"]=="cluster":assert w[6*n-3:].startswith(p["prefix"])
            else:
                s=w[6*n-3:]
                v=int(s.replace("R","1").replace("L","0"),2)
                j=(v-0x243F6A8885A308D3)*pow(0x9E3779B97F4A7C15,-1,1<<len(s))%(1<<len(s))
                assert start<=j<end
            assert 0<int(q["time"])<int(r["clocks"])
            assert 0<=int(q["index"])<len(targets.splits(n))
            assert n==10
            ids.add(w)
            words.add((w,*map(int,(q["time"],q["index"],q["x"],q["y"],q["heading"]))))
        totals[p["name"]]=ids
        assert len(ids)==int(r["hits"])
    assert totals['pilot']==totals['controls']
    assert all(r['other_splits']=='0' for r in filters)
    intervals=sorted((int(p["first_index"]),int(p["stop_index"])) for p in plans if p["name"]!="controls")
    assert all(a<b for a,b in intervals)
    assert all(b<=c for (a,b),(c,d) in zip(intervals,intervals[1:]))
    print(sum(b-a for a,b in intervals),"suffix indices checked",len(words),"positive words")
    return words

def independent(tmp,rows,folder=BASE):
    for cc,std,file,exe in [("cc","c11","check_window.c","forward"),("c++","c++17","replay.cpp","replay")]:
        subprocess.run([cc,"-O3","-DWIDE_TAPE","-std="+std,ROOT/"tools"/file,"-o",tmp/exe],check=True)
    subprocess.run(["c++","-std=c++17","-O3",LIB/"usage.cpp","-o",tmp/"usage"],check=True)
    raw=subprocess.check_output([tmp/"usage"],input="".join(f"{r['rule']} {r['time']}\n" for r in rows),text=True)
    output=raw.split("end\n")
    assert output[-1]==""
    for r,response in zip(rows,output[:-1],strict=True):
        computed=prefix_table.one(r["n"],split(r),r["rule"],r["time"],"orders732",response)
        assert all(r[k]==v for k,v in computed.items())
        replay(r,folder/name(r),tmp)
    for n in (9,10):
        app=tmp/("sparse"+str(n))
        subprocess.run(["c++","-std=c++17","-O3",f"-DREF={n}",BASE/"edge.cpp","-o",app],check=True)
        for r in rows:
            if r["n"]!=n:continue
            data=subprocess.check_output([app,(BASE if n==10 else BASE.parent/"period-652")/f"targets{n}.txt",str(r["time"]+1)],
                input=r["rule"]+"\n",text=True,stderr=subprocess.DEVNULL)
            assert data.split()==["hit",r["rule"],*map(str,[r["time"],targets.splits(n).index(split(r)),r["x"],r["y"],r["heading"]])]

def bridges():
    paths=returns.pathmap()
    assert len(paths)==64 and max(map(len,paths.values()))==24
    used=set()
    for (p,q),v in paths.items():
        for t in v:
            assert not target.zone(*p[:2])
            used.add(p[:2])
            p=boundary.turn(p,t)
        assert p==q
    assert len(used)==32
    plans=returns.programs()
    assert list(plans)==['00','01','10','11']
    import json
    assert json.loads((BASE/'example.json').read_text())==json.loads(json.dumps(list(returns.prepare(5,(0,0,1)))))
    for n in range(5,11):
        jobs=[]
        entries=[]
        for d in targets.splits(n):
            if d[2]==n-2:continue
            for code in plans:
                jobs.append(returns.instruction(n,d,code,plans,paths))
                entries.append(d)
        word,cases=returns.compile_seeds(n,jobs)
        assert word.startswith(target.prefix(n)) and primitive(word)==word
        for d,case in zip(entries,cases,strict=True):
            assert len(case[1])<=32
            returns.replay(n,d,word,case)
    print("64 exterior routes and all four schedules for every short split through reference ten")

def check(blank,raw):
    bridges()
    hits=search(raw)
    fixed=read_rows(BASE/'fixed10.csv')
    by={int(r['order']):r for r in fixed}
    assert len(by)==len(fixed)==len({r['traversal_id']for r in fixed})
    assert list(by)==sorted({min(j,377-j)for w,t,j,x,y,h in hits})
    ledger=read_rows(BASE/'orders.csv')
    assert len(ledger)==189
    for i,r in enumerate(ledger):
        assert int(r['order'])==i and split(r)==targets.splits(10)[i]
        assert tuple(int(r['partner_'+k]) for k in 'abc')==target.flip(10,split(r))
        assert r['blank']==('proved'if i in by else 'open')
        for k,v in zip(('rule','path','proof_clock'),('rule','path','time')):
            assert r[k]==by.get(i,{}).get(v,'')
    general={'Ports00','Ports01','Ports10','Ports11','Collar','Four','Limits','Bridges','Playback'}
    mods=general.copy()
    for m in general:verify_module(m,None,())
    assert 'does not depend on any axioms' in (BASE/'Bridges.txt').read_text()
    rows=[]
    phases=[]
    n=10
    num=189
    length=88
    visits=read_rows(BASE/'visits.csv')
    assert len(visits)==len(fixed)
    for q,projection in zip(fixed,visits,strict=True):
        for d in [split(q),target.flip(10,split(q))]:
            assert target.lookup(10,d,88)==(q["rule"],int(q["time"]),split(q))
        m,s=proof492.blank(q)
        assert m not in mods
        verify_module(m,s,("primitive","aligned","entered","traversal","least"))
        mods.add(m)
        r={k:v if k in ("source","rule","shape_id","traversal_id") else int(v)for k,v in q.items()}
        rows.append(r)
        w,t,d,p=r["rule"],r["time"],split(r),r["period"]
        j=targets.splits(n).index(d)
        assert (w,t,j,r["x"],r["y"],r["heading"]) in hits
        assert r["order"]==min(j,2*num-1-j)
        assert len(w)==length==r["length"] and r["n"]==n and p==80*n-68
        assert t==r["certified_from"] and r["shape_id"]==SID
        assert r["B"]==max(6*n-3,r["peak"])
        assert r["threshold"]==target.threshold(target.cycle(w,r["B"]))
        folder=BASE/m
        trace,u=record(r,folder/"trace.csv")
        assert window(r,folder,trace)==(r["path"]-1,r["full"]+3*p)
        assert (u+u).find(exceptional(n,d)+exceptional(n,target.flip(n,d)))==(t-r["full"])%p
        assert (folder/"plate.png").read_bytes().startswith(b"\x89PNG\r\n\x1a\n")
        phases.extend(map(strings,approach.check_case(r)))
        if blank:
            a,pose,spelling=itinerary.readout(n,itinerary.actual(w,t))
            assert d==a and pose==(r["x"],r["y"],r["heading"]) and spelling==target.cycle(w,r["B"])
            if len(spelling)>=len(w):assert itinerary.compile_word(spelling,len(w))==w
        assert projection['rule']==w and projection['same_inlets']==projection['same_exits']=='1'
        assert len(projection['observed'])==109
        assert projection['observed'].count('F')==projection['observed'].count('G')==9
        if blank:assert projection==strings(boundary.observe(q))
    assert phases==read_rows(BASE/'gates.csv')
    records=collar.dataset(BASE.parent)+fixed
    checks=read_rows(BASE/'collar.csv')
    assert len(records)==len(checks)
    for r,q in zip(records,checks,strict=True):
        assert r['rule']==q['rule']
        m=int(q['n'])-2
        for z in 'FG':
            assert [int(q[z+k])for k in ('','pre','east','south','sr','nr')]==[m+1,2*m+1,m,m+1,1,0]
        if blank:assert strings(collar.profile(r))==q
    bounds=read_rows(BASE/"bounds.csv")
    top=max(int(r["B"])for r in bounds)
    words=set()
    for r,q in zip(bounds,fixed,strict=True):
        assert all(q[k]==v for k,v in r.items() if k!="B")
        assert r["B"]==r["threshold"]
        m,s=proof492.uniform(r)
        verify_module(m,s,("bounded","every"))
        mods.add(m)
        prefix,T,d=target.lookup(10,split(r))
        assert (prefix,T,d)==(target.cycle(r["rule"],int(r["B"])),int(r["time"]),split(r))
        source=target.cycle(prefix+"L"*len(prefix),top)
        for bits in range(256):
            letters=format(bits,"08b").translate(str.maketrans("01","LR"))
            w=itinerary.carry(source,letters)
            assert primitive(w)==w and w[top:-1]==letters and w.startswith(prefix)
            words.add(w)
    assert len(words)==len(fixed)*256
    extras=read_rows(BASE/'extras9.csv')+read_rows(BASE/'extras10.csv')
    odd=read_rows(BASE/'anomalies.csv')
    assert {r['rule'] for r in odd}=={q['rule'] for q in extras}
    assert len(extras)==len(odd)
    assert {r['order']for r in extras}=={'49','54','66','104','42'}
    assert sorted(int(q['order'])for q in odd if int(q['F'])==10)==[49,104]
    extra_gates=[]
    for q,v in zip(extras,read_rows(BASE/'alternate.csv')+read_rows(BASE/'bonus.csv'),strict=True):
        m,s=proof492.blank(q)
        verify_module(m,s,('primitive','aligned','entered','traversal','least'))
        mods.add(m)
        r={k:u if k in ('source','rule','shape_id','traversal_id') else int(u) for k,u in q.items()}
        n=r['n']
        assert (n,r['period'],r['length']) in ((9,652,82),(10,732,88)) and r['shape_id']==SID
        assert r['time']==r['certified_from']
        d=split(r)
        j=targets.splits(n).index(d)
        assert min(j,len(targets.splits(n))-1-j)==r['order']
        assert v==strings(boundary.observe(q))
        ext=next(h for h in odd if h['rule']==q['rule'])
        assert all(ext[k]==q[k]for k in ('time','x','y','heading','a','b','c','order'))
        assert all(str(u)==ext[k]for k,u in collar.profile(q).items())
        assert v['observed'].count('F')==int(ext['F']) and v['observed'].count('G')==n-1
        assert int(v['visits'])==12*n-11-(n-1)+int(ext['F'])
        tr,u=record(r,BASE/m/'trace.csv')
        assert (u+u).find(exceptional(n,d)+exceptional(n,target.flip(n,d)))==(r['time']-r['full'])%r['period']
        assert window(r,BASE/m,tr)==(r['path']-1,r['full']+3*r['period'])
        assert (BASE/m/'plate.png').read_bytes().startswith(b'\x89PNG\r\n\x1a\n')
        extra_gates.extend(map(strings,approach.check_case(q)))
        rows.append(r)
    assert {p.stem for p in BASE.glob("*.lean")}==mods
    assert sorted(mods)==(BASE/"modules.txt").read_text().splitlines()
    assert sorted("replaying "+m for m in mods)==sorted((BASE/"kernel.txt").read_text().splitlines())
    assert extra_gates==read_rows(BASE/'extra_gates.csv')+read_rows(BASE/'bonus_gates.csv')
    if blank:
        with tempfile.TemporaryDirectory() as tmp:
            import census
            exe=Path(tmp)/'outer'
            subprocess.run(['c++','-std=c++17','-O3',BASE/'outer.cpp','-o',exe],check=True)
            data=census.run(census.positives(BASE.parent),exe)
            assert [strings(r)for r in data if census.unusual(r)]==odd
            print(len(data),'distinct blank entrance records in the exterior census')
            independent(Path(tmp),rows)
    print("v1.46.0 snapshot",len(fixed),"period-732 blank orders,",189-len(fixed),"open,",len(checks),"selected exterior observations,",len(mods),"Lean modules.")

if __name__=="__main__":
    assert __debug__
    parser=argparse.ArgumentParser()
    parser.add_argument("--blank",action="store_true")
    parser.add_argument("--raw")
    options=parser.parse_args()
    check(options.blank,options.raw)
