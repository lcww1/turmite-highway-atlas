"""Verify the complete sets at periods 412 and 572, their evidence and the combined proof inputs."""
import argparse
from collections import Counter
from pathlib import Path
import subprocess,sys,tempfile
from verify_extensions import record,replay,window,ROOT,shape_word,digest
from verify_shapes import read_rows
from verify_family24 import SID
from shape_geometry import primitive

BASE=ROOT/"data/family-24/period-572"
OLD=BASE.parent/"realisation"
sys.path[:0]=[str(BASE),str(OLD),str(OLD.parent/"period-492")]
import target, prefix_table
import approach, early, gate_audit
import proof492 as proofs, combined, targets, payload, itinerary
from verify_exceptions import exceptional


def verify_lean(name,expected,theorems,namespace=None):
    s=(BASE/(name+".lean")).read_text()
    if expected is not None:
        assert s==expected
    assert all(word not in s for word in ("sorry","admit","native_decide","axiom "))
    text=" ".join((BASE/(name+".txt")).read_text().split())
    assert "error:" not in text and "sorry" not in text
    for th in theorems:
        axioms="[propext, Quot.sound]" if th=="primitive" else "[propext, Classical.choice, Quot.sound]"
        assert f"'{namespace or name}.{th}' depends on axioms: {axioms}" in text, (name,th)


def replay_all(tmp,rows):
    for cc,std,file,name in [("cc","c11","check_window.c","forward"),("c++","c++17","replay.cpp","replay")]:
        subprocess.run([cc,"-O3","-DWIDE_TAPE","-std="+std,ROOT/"tools"/file,"-o",tmp/name],check=True)
    subprocess.run(["c++","-std=c++17","-O3",OLD/"usage.cpp","-o",tmp/"usage"],check=True)
    raw=subprocess.check_output([tmp/"usage"],input="".join(f"{r['rule']} {r['time']}\n" for r in rows),text=True)
    output=raw.split("end\n")
    assert output[-1]==""
    for r,response in zip(rows,output[:-1],strict=True):
        d=tuple(r[k] for k in "abc")
        computed=prefix_table.one(r["n"],d,r["rule"],r["time"],"orders572",response)
        assert all(r[k]==v for k,v in computed.items())
        replay(r,BASE/("Small"+str(r["length"])+"x"+str(r["path"])),tmp)


def checks_for_search(raw):
    plans=read_rows(BASE/"plans.csv")
    scans=read_rows(BASE/"screen.csv")
    proposals=read_rows(BASE/"proposals.csv")
    edges=read_rows(BASE/"boundary.csv")
    assert len({p["name"] for p in plans})==len(plans)
    for p,r,b in zip(plans,scans,edges,strict=True):
        assert all(p[k]==r[k] for k in p)
        group=[q for q in proposals if q["scan"]==p["name"]]
        assert len(group)==len({q["rule"] for q in group})==int(r["hits"])
        assert b==dict(name=p["name"],replayed=r["edge_exits"],extra="0",edge_hash=r["edge_hash"])
        assert int(r["words"])>=int(r["hits"])+int(r["edge_exits"])
        for h in group:
            n=int(r["n"])
            w=h["rule"]
            assert 0<=int(h["time"])<int(r["clocks"])
            assert int(p["min_letters"])<=len(w)<=int(p["max_letters"])
            assert w.startswith(target.prefix(n)) and primitive(w)==w
            if p["mode"]=="sample":
                suffix=w[6*n-3:]
                k=int(suffix.translate(str.maketrans("LR","01")),2)
                j=(k-0x243F6A8885A308D3)*pow(0x9E3779B97F4A7C15,-1,1<<len(suffix))%(1<<len(suffix))
                assert int(p["first_index"])<=j<int(p["stop_index"])
                assert int(p["min_rights"])<=suffix.count("R")<=int(p["max_rights"])
    assert len({r["rule"]for r in proposals[:62]})==62
    assert [int(r["words"]) for r in scans[:4]][0]==4194304
    assert sum(int(r["words"]) for r in scans[:4])==2**27-1
    prev=[h for h in read_rows(BASE.parent/"period-492/proposals.csv") if h["scan"]=="try6"]
    assert {min(int(h["index"]),29-int(h["index"]))for h in prev}==set(range(15))-{11}
    if raw:
        for f in ("screen.csv","proposals.csv","boundary.csv"):
            assert (raw/f).read_bytes()==(BASE/f).read_bytes()
    return {(h["rule"],int(h["time"]),int(h["index"]),int(h["x"]),int(h["y"]),int(h["heading"])) for h in proposals+prev}


def check_template(blank):
    rows=read_rows(BASE/"field.csv")
    for stage,num,factor,sub in [("full",39,86,101),("reduced",35,74,80)]:
        part=[r for r in rows if r["stage"]==stage]
        assert len(part)==len({(r["x"],r["y"]) for r in part})==num
        assert sum(int(r["factor"])for r in part)==factor and sum(int(r["subtract"])for r in part)==sub
        for label,x,y in [("a",-4,-3),("b",-2,-5),("c",2,-3)]:
            assert {(int(r["x"]),int(r["y"]))for r in part if r["variable"]==label}=={
                (x+i,y+j) for i in range(2) for j in range(2)}
    for n in range(5,13):
        for d in targets.splits(n):
            g=approach.history(n,d,"full")
            assert g==target.history(n,d)
            assert sum(g.values())+4*sum(d)==86*n-101
            short=d[2]<n-2
            q=approach.earlier(n,d)
            if short:
                assert sum(q.values())+4*sum(d)==74*n-80
            assert approach.prefer(n,d)[2]<n-2
    r,=read_rows(BASE/"early.csv")
    assert [int(r[k])for k in ["n","horizon","first_free","free_peak","leaves","moves","probes","entries"]]==[
        8,3500,1913,69,531894,94345546,0,0]
    cnt=list(map(int,r["counts"].split()))
    assert len(cnt)==70 and sum(a<<(69-j) for j,a in enumerate(cnt))==1<<69
    if blank:
        assert {k:str(v)for k,v in early.run(8,3500).items()}==r
        with tempfile.TemporaryDirectory() as temp:
            exe=Path(temp)/"branches"
            subprocess.run(["c++","-std=c++17","-O3",BASE/"branches.cpp","-o",exe],check=True)
            a,b,c=subprocess.check_output([exe,"8","3500"],text=True).splitlines()
            assert list(map(int,a.split()))==[8,3500,94345546,531894,0]
            assert (b.strip(),c.strip())==(r["first_reads"],r["counts"])


def check(blank=False,raw=None):
    hits=checks_for_search(raw)
    check_template(blank)
    general={"Mass":("outside_panel","entrance_mass","approach_mass"),"Rays":("value22",),"Peel":("one","loops"),"Door":("short","long","two_gates","protected_tail","realise"),
             "OneGate":("change_phase","one_gate"),"Stencil":("stencil","construct"),"Timing":("safe_tail","earliest","encode")}
    for name,th in general.items():verify_lean(name,None,th,"TurmiteLean.Highways.SingleRight.Second.Atlas.Peel")
    mods=set(general)
    decoded=[]
    phases=[]
    for n,count,size in [(6,15,53),(8,70,72)]:
        assert targets.table(n)==(BASE/f"targets{n}.txt").read_text()
        splits=targets.splits(n)
        assert len(splits)==2*count
        words=[exceptional(n,d)+exceptional(n,target.flip(n,d)) for d in splits]
        ids={digest(shape_word(u)):min(j,2*count-1-j) for j,u in enumerate(words)}
        assert len(ids)==count
        rows=read_rows(BASE/f"roster{n}.csv")
        fixed=read_rows(BASE/f"fixed{n}.csv")
        assert [int(r["order"]) for r in fixed]==list(range(count))
        assert min(int(r["length"]) for r in fixed)==size
        assert len(rows)==len({r["rule"] for r in rows})
        assert all(q in rows for q in fixed)
        if n==8:
            for group,num in [("pilot",27),("middle",62),("first68",68)]:
                parts=read_rows(BASE/(group+".csv"))
                assert len(parts)==len({r["order"] for r in parts})==num and all(q in rows for q in parts)
        for q in rows:
            name,source=proofs.blank(q)
            verify_lean(name,source,("primitive","aligned","entered","traversal","least"))
            assert name not in mods
            mods.add(name)
            r={k:v if k in ("source","rule","shape_id","traversal_id") else int(v) for k,v in q.items()}
            d=tuple(r[k] for k in "abc")
            j=splits.index(d)
            w,t,p=r["rule"],r["time"],r["period"]
            assert (w,t,j,r["x"],r["y"],r["heading"]) in hits
            assert len(w)==r["length"] and primitive(w)==w and w.startswith(target.prefix(n))
            assert r["n"]==n and t==r["certified_from"] and p==80*n-68
            assert r["order"]==ids[r["traversal_id"]]==splits.index(target.key(n,d))
            assert r["shape_id"]==SID and r["B"]==max(6*n-3,r["peak"])
            assert r["threshold"]==target.threshold(target.cycle(w,r["B"]))
            path=BASE/name
            trace,word=record(r,path/"trace.csv")
            assert window(r,path,trace)==(r["path"]-1,r["full"]+3*p)
            assert (word+word).find(words[j])==(t-r["full"])%p
            assert (path/"plate.png").read_bytes().startswith(b"\x89PNG\r\n\x1a\n")
            if q in fixed:
                assert all(target.lookup(n,e,len(w))==(w,t,d) for e in (d,target.flip(n,d)))
            if blank:
                split,pose,s=itinerary.readout(n,itinerary.actual(w,t))
                assert split==d and pose==(r["x"],r["y"],r["heading"])
                assert s==target.cycle(w,r["B"]) and itinerary.compile_word(s,len(w))==w
            for item in approach.check_case(r):
                assert item["clock"]>(1913 if n==8 else 2112)
                phases.append({k:str(v) for k,v in item.items()})
            decoded.append(r)
        name=f"Orders{n}"
        verify_lean(name,combined.assemble(BASE,n),("every_order",))
        mods.add(name)
        print(f"{count} orders at period {80*n-68}. Lengths {dict(Counter(r['length'] for r in fixed))}.",flush=True)
    assert phases==read_rows(BASE/"gates.csv")
    caps=read_rows(BASE/"bounds.csv")
    top=max(int(c["B"])for c in caps)
    assert len(caps)==70
    all_words=set()
    for i,r in enumerate(caps):
        assert int(r["order"])==i and any(all(q[k]==v for k,v in r.items() if k!="B") for q in rows)
        name,source=proofs.uniform(r)
        verify_lean(name,source,("bounded","every"))
        mods.add(name)
        prefix,t,d=target.lookup(8,splits[i])
        assert prefix==target.cycle(r["rule"],int(r["B"])) and target.threshold(prefix)==len(prefix)
        assert t==int(r["time"]) and d==tuple(int(r[k]) for k in "abc")
        src=target.cycle(prefix+"L"*len(prefix),top)
        for j in range(256):
            bits=format(j,"08b").translate(str.maketrans("01","LR"))
            w=itinerary.carry(src,bits)
            assert len(w)==top+9 and w[top:-1]==bits and primitive(w)==w and w.startswith(prefix)
            all_words.add(w)
    assert len(all_words)==70*256
    verify_lean("AllTails",payload.build(BASE),("any_payload",))
    mods.add("AllTails")
    assert len(mods)==len(decoded)+80 and {p.stem for p in BASE.glob("*.lean")}==mods
    assert sorted(mods)==(BASE/"modules.txt").read_text().splitlines()
    assert sorted("replaying "+m for m in mods)==sorted((BASE/"kernel.txt").read_text().splitlines())
    if blank:
        with tempfile.TemporaryDirectory() as d:
            exe=Path(d)/"gate"
            subprocess.run(["c++","-std=c++17","-O3","-DLANES=8",BASE/"gate.cpp","-o",exe],check=True)
            total,match,_=gate_audit.compare(exe,BASE)
            print(f"35-site check of {total} positive controls. All {match} with c=3 recovered.")
            replay_all(Path(d),decoded)
    print(f"{len(decoded)} blank witnesses, {len(mods)} proof modules and {len(all_words):,} length-{top+9} examples checked.")
if __name__=="__main__":
    if not __debug__:raise SystemExit("Enable Python assertions")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blank",action="store_true")
    parser.add_argument("--raw",type=Path)
    args=parser.parse_args()
    check(args.blank,args.raw)
