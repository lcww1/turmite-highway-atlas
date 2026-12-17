"""Check the two order tables, onset records and boundary schedules."""
import argparse,subprocess,sys,tempfile
from collections import Counter
from pathlib import Path
from verify_extensions import record,replay,window,ROOT,shape_word,digest
from verify_shapes import read_rows
from verify_family24 import SID
from verify_exceptions import exceptional
from shape_geometry import primitive
BASE=ROOT/"data/family-24/period-652"
PREV=BASE.parent/"period-572"
LIB=BASE.parent/"realisation"
sys.path[:0]=[str(BASE),str(PREV),str(LIB),str(BASE.parent/"period-492")]
import target,approach,targets,boundary,prefix_table,itinerary,proof492,combine9,free9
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
        for f in ("proposals.csv","filters.csv","screen.csv","other_phases.csv"):
            assert (repeat/f).read_bytes()==(BASE/f).read_bytes()
    for n in (8,9):
        assert (BASE/f"targets{n}.txt").read_text()==targets.table(n)
    assert (BASE/"gate8.txt").read_bytes()==(PREV/"gate8.txt").read_bytes()
    assert (BASE/"gate.cpp").read_bytes()==(PREV/"gate.cpp").read_bytes()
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
            if n==8:assert int(q["index"])%7==3
            ids.add(w)
            words.add((w,*map(int,(q["time"],q["index"],q["x"],q["y"],q["heading"]))))
        totals[p["name"]]=ids
        assert len(ids)==int(r["hits"])
    other=read_rows(BASE/"other_phases.csv")
    assert all(int(q["index"])%7!=3 and len(q["rule"])==72 for q in other)
    assert Counter(q["scan"] for q in other)==Counter({p["name"]:int(p["other_splits"]) for p in filters})
    assert totals["nineA"]==totals["controls"]
    return words

def independent(tmp,rows):
    for cc,std,file,exe in [("cc","c11","check_window.c","forward"),("c++","c++17","replay.cpp","replay")]:
        subprocess.run([cc,"-O3","-DWIDE_TAPE","-std="+std,ROOT/"tools"/file,"-o",tmp/exe],check=True)
    subprocess.run(["c++","-std=c++17","-O3",LIB/"usage.cpp","-o",tmp/"usage"],check=True)
    raw=subprocess.check_output([tmp/"usage"],input="".join(f"{r['rule']} {r['time']}\n" for r in rows),text=True)
    output=raw.split("end\n")
    assert output[-1]==""
    for r,response in zip(rows,output[:-1],strict=True):
        computed=prefix_table.one(r["n"],split(r),r["rule"],r["time"],"orders652",response)
        assert all(r[k]==v for k,v in computed.items())
        replay(r,BASE/name(r),tmp)
    for n in (8,9):
        app=tmp/("sparse"+str(n))
        subprocess.run(["c++","-std=c++17","-O3",f"-DREF={n}",BASE/"edge.cpp","-o",app],check=True)
        for r in rows:
            if r["n"]!=n:continue
            data=subprocess.check_output([app,BASE/f"targets{n}.txt",str(r["time"]+1)],
                input=r["rule"]+"\n",text=True,stderr=subprocess.DEVNULL)
            assert data.split()==["hit",r["rule"],*map(str,[r["time"],targets.splits(n).index(split(r)),r["x"],r["y"],r["heading"]])]
    app=tmp/"earlier"
    subprocess.run(["c++","-O3","-std=c++17","-DLANES=8",BASE/"gate.cpp","-o",app],check=True)
    for r in rows:
        if r["n"]!=8:continue
        T=r["time"]
        line=subprocess.check_output([app,BASE/"gate8.txt",str(T+1+T%2)],input=r["rule"]+"\n",
                                     text=True,stderr=subprocess.DEVNULL)
        assert line.split()==["hit",r["rule"],*map(str,[T,targets.splits(8).index(split(r)),r["x"],r["y"],r["heading"]])]

def projections(blank,rows):
    for n in range(5,11):
        expected=boundary.build(n,(0,0,0))
        for d in targets.splits(n):
            if d[2]<n-2:assert boundary.build(n,d)==expected
    previous=[r for f in (PREV.parent/"period-492/fixed5.csv",PREV/"fixed6.csv",
              PREV.parent/"period-492/fixed7.csv",PREV/"roster8.csv") for r in read_rows(f)]
    table=read_rows(BASE/"visits.csv")
    for q,r in zip(table,previous+rows,strict=True):
        n=int(q["n"])
        assert n==int(r["n"]) and q["rule"]==r["rule"] and q["order"]==str(r["order"])
        d=split(q)
        assert d==(target.flip(n,split(r)) if int(q["phase"]) else split(r))
        assert q["proposed"]=="".join(x for x,_ in boundary.trips(n,d))
        v,observed=boundary.simulate(n,q["observed"])
        expected=boundary.build(n,d)
        assert v==approach.history(n,d)
        assert len(observed)==int(q["visits"])==12*n-11
        assert sum(v.values())==int(q["departures"])==74*n-80-4*sum(d)
        pairs=Counter((a,p)for a,t,p in observed)
        assert (pairs==expected)==bool(int(q["same_pairs"]))
        assert (q["observed"]==q["proposed"])==bool(int(q["same_order"]))
        for i,k in [(0,"same_inlets"),(1,"same_exits")]:
            assert q[k]=="1" and Counter(x[i]for x in pairs.elements())==Counter(x[i]for x in expected.elements())
        times=list(map(int,q["clocks"].split()))
        assert len(times)==len(observed)
        assert all(ta+len(s)<tb for ta,(_,s,_),tb in zip(times,observed,times[1:]))
        if blank:assert strings(boundary.observe(r))==q
    runs=[q for q in table if q["n"]=="8" and q["order"]=="66" and len(q["rule"])==72]
    assert len(runs)==2 and runs[0]["observed"]==runs[1]["observed"]
    gaps=[]
    for q in runs:
        clocks=list(map(int,q["clocks"].split()))
        clocks.append(next(r["time"] for r in rows if r["rule"]==q["rule"])-75)
        gaps.append([t-s for s,t in zip(clocks,clocks[1:])])
    assert [i+1 for i,(x,y) in enumerate(zip(*gaps)) if x!=y]==[9,16,18,24,25,34,61]
    assert [g[24] for g in gaps]==[27870,18]
    print(len(table),"histories,",sum(int(q["same_order"]) for q in table),"exact schedules,",sum(int(q["same_pairs"]) for q in table),"matching pair inventories.",flush=True)

def check(blank=False,raw=None):
    hits=search(raw)
    general={"Boundary":("Run.valid",), "Load":("load",),"Match":("target",),
             "Inventory":("flux","size","duration"),"Supply":("execute","sufficient"),"Lock":("rigid",),"Conservation":("balances","ledger","conservation")}
    for m,ts in general.items():verify_module(m,None,ts,"TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary")
    mods=set(general)
    rows=[];phases=[]
    for n,num,length in [(8,70,72),(9,120,82)]:
        fixed=read_rows(BASE/f"fixed{n}.csv")
        assert [int(r["order"])for r in fixed]==list(range(num))
        assert len({q["traversal_id"]for q in fixed})==num
        roster=read_rows(BASE/f"roster{n}.csv")
        if n==8:
            old=read_rows(PREV/"fixed8.csv")
            for i,r in enumerate(old):
                if len(r["rule"])==72:assert r==fixed[i]
                else:
                    assert i in (59,66) and target.lookup(n,split(r),73)[0]==r["rule"]
                    assert fixed[i] in roster
        else:assert fixed==roster
        for q in fixed:
            assert len(q["rule"])==length
            for d in (split(q),target.flip(n,split(q))):
                assert target.lookup(n,d,length)==(q["rule"],int(q["time"]),split(q))
        for q in roster:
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
        m=f"Direct{n}"
        verify_module(m,combine9.assemble(BASE,n),("every_order",))
        mods.add(m)
        print(num,"orders at",length,"letters.",flush=True)
    assert phases==read_rows(BASE/"gates.csv")
    projections(blank,rows)
    bounds=read_rows(BASE/"bounds.csv")
    top=max(int(r["B"])for r in bounds)
    words=set()
    for r,q in zip(bounds,fixed,strict=True):
        assert all(q[k]==v for k,v in r.items() if k!="B")
        assert r["B"]==r["threshold"]
        m,s=proof492.uniform(r)
        verify_module(m,s,("bounded","every"))
        mods.add(m)
        prefix,T,d=target.lookup(9,split(r))
        assert (prefix,T,d)==(target.cycle(r["rule"],int(r["B"])),int(r["time"]),split(r))
        source=target.cycle(prefix+"L"*len(prefix),top)
        for bits in range(256):
            letters=format(bits,"08b").translate(str.maketrans("01","LR"))
            w=itinerary.carry(source,letters)
            assert primitive(w)==w and w[top:-1]==letters and w.startswith(prefix)
            words.add(w)
    assert len(words)==30720
    verify_module("Tails9",free9.build(BASE),("any_payload",))
    mods.add("Tails9")
    assert {p.stem for p in BASE.glob("*.lean")}==mods
    assert sorted(mods)==(BASE/"modules.txt").read_text().splitlines()
    assert sorted("replaying "+m for m in mods)==sorted((BASE/"kernel.txt").read_text().splitlines())
    if blank:
        with tempfile.TemporaryDirectory() as f:independent(Path(f),rows)
    print(f"{len(rows)} direct blank witnesses, {len(mods)} proof modules, {len(words):,} words at length {top+9} checked.")

if __name__=="__main__":
    if not __debug__:raise SystemExit("Enable Python assertions.")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--blank",action="store_true")
    p.add_argument("--raw",type=Path)
    args=p.parse_args()
    check(args.blank,args.raw)
