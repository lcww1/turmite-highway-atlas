"""Verify the complete sets for reference lengths five through seven, their evidence and the combined proof inputs."""
import argparse
from collections import Counter
from pathlib import Path
import subprocess,sys,tempfile
from verify_extensions import record,replay,window,ROOT,shape_word,digest
from verify_shapes import read_rows
from verify_family24 import SID
from shape_geometry import primitive

BASE=ROOT/"data/family-24/period-492"
OLD=BASE.parent/"realisation"
sys.path[:0]=[str(BASE),str(OLD)]
import target, prefix_table
import proof492 as proofs, combined, targets, payload, itinerary
from verify_exceptions import exceptional


def verify_lean(name,expected,theorems):
    s=(BASE/(name+".lean")).read_text()
    if expected is not None:
        assert s==expected
    assert all(word not in s for word in ("sorry","admit","native_decide","axiom "))
    text=" ".join((BASE/(name+".txt")).read_text().split())
    assert "error:" not in text and "sorry" not in text
    for th in theorems:
        axioms="[propext, Quot.sound]" if th=="primitive" else "[propext, Classical.choice, Quot.sound]"
        assert f"{name}.{th}' depends on axioms: {axioms}" in text


def replay_all(tmp,rows):
    for cc,std,file,name in [("cc","c11","check_window.c","forward"),("c++","c++17","replay.cpp","replay")]:
        subprocess.run([cc,"-O3","-DWIDE_TAPE","-std="+std,ROOT/"tools"/file,"-o",tmp/name],check=True)
    subprocess.run(["c++","-std=c++17","-O3",OLD/"usage.cpp","-o",tmp/"usage"],check=True)
    raw=subprocess.check_output([tmp/"usage"],input="".join(f"{r['rule']} {r['time']}\n" for r in rows),text=True)
    output=raw.split("end\n")
    assert output[-1]==""
    for r,response in zip(rows,output[:-1],strict=True):
        d=tuple(r[k] for k in "abc")
        computed=prefix_table.one(r["n"],d,r["rule"],r["time"],"orders492",response)
        assert all(r[k]==v for k,v in computed.items())
        replay(r,BASE/("Small"+str(r["length"])+"x"+str(r["path"])),tmp)


def check(blank=False,raw=None):
    plans=read_rows(BASE/"plans.csv")
    scans=read_rows(BASE/"screen.csv")
    proposals=read_rows(BASE/"proposals.csv")
    assert len({g["name"] for g in plans})==len(plans)
    for p,r in zip(plans,scans,strict=True):
        assert all(r[k]==v for k,v in p.items())
        assert int(r["words"])>=int(r["edge_exits"])+int(r["hits"])
        group=[h for h in proposals if h["scan"]==p["name"]]
        assert len(group)==len({h["rule"] for h in group})==int(r["hits"])
        assert all(0<=int(h["time"])<int(r["clocks"]) and
                   int(p["min_letters"])<=len(h["rule"])<=int(p["max_letters"]) for h in group)
    import early
    for r in read_rows(BASE/"early.csv"):
        n,t=int(r["n"]),int(r["horizon"])
        assert r["entries"]==r["probes"]=="0"
        cnt=list(map(int,r["counts"].split()))
        peak=int(r["free_peak"])
        assert sum(cnt)==int(r["leaves"]) and len(cnt)==peak+1
        assert sum(a<<(peak-j) for j,a in enumerate(cnt))==1<<peak
        if blank:
            assert {k:str(v) for k,v in early.run(n,t).items()}==r
            with tempfile.TemporaryDirectory() as temp:
                exe=Path(temp)/"branches"
                subprocess.run(["c++","-std=c++17","-O3",BASE/"branches.cpp","-o",exe],check=True)
                a,b,c=subprocess.check_output([exe,str(n),str(t)],text=True).splitlines()
                assert list(map(int,a.split()))==[n,t,int(r["moves"]),int(r["leaves"]),0]
                assert (b.strip(),c.strip())==(r["first_reads"],r["counts"])
    assert sum(int(s["words"]) for s in scans if s["n"]=="7" and s["name"]!="pilot")==46137344
    assert len({r["rule"] for r in proposals})==1007 and len(proposals)==1073
    for r,b in zip(scans,read_rows(BASE/"boundary.csv"),strict=True):
        assert b==dict(name=r["name"],replayed=r["edge_exits"],extra="0",edge_hash=r["edge_hash"])
    assert [int(s["words"])for s in scans]==[4194304,4194304,8388608,7119516,26434916,114688,393215,1048576,65536,2097151]
    assert [int(s["edge_exits"])for s in scans]==[0,23801,0,10174,0,4,7,16461,5,26753]
    hits={(h["rule"],int(h["time"]),int(h["index"]),int(h["x"]),int(h["y"]),int(h["heading"])) for h in proposals}
    mods={"ClockBound","Diversity","Itinerary","UniqueOrder","AllTails"}
    verify_lean("ClockBound",None,("exact_width","bounded","covered"))
    verify_lean("Diversity",None,("many","measured","any_realised"))
    verify_lean("Itinerary",None,("fixed_length","free_length","common"))
    verify_lean("UniqueOrder",None,("unique",))
    verify_lean("AllTails",payload.build(BASE),("any_payload",))
    decoded=[]
    for n,count in [(5,4),(6,15),(7,36)]:
        assert targets.table(n)==(BASE/f"targets{n}.txt").read_text()
        splits=targets.splits(n)
        assert len(splits)==2*count
        words=[exceptional(n,d)+exceptional(n,target.flip(n,d)) for d in splits]
        ids={digest(shape_word(u)):min(j,2*count-1-j) for j,u in enumerate(words)}
        assert len(ids)==count
        rows=read_rows(BASE/f"roster{n}.csv")
        fixed=read_rows(BASE/f"fixed{n}.csv")
        size=int(fixed[0]["length"])
        assert size=={5:43,6:54,7:64}[n]
        assert [int(r["order"]) for r in fixed]==list(range(count))
        assert {int(r["length"]) for r in fixed}=={size}
        assert len(rows)==len({r["rule"] for r in rows})==(103 if n==7 else count)
        assert all(q in rows for q in fixed)
        if n==7:
            assert size==64
            first=read_rows(BASE/"first36.csv")
            assert [int(r["order"]) for r in first]==list(range(count))
            assert all(q in rows for q in first)
            assert Counter(int(r["length"]) for r in first)=={61:32,64:4}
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
                assert all(target.lookup(n,e,size)==(w,t,d) for e in (d,target.flip(n,d)))
            if blank or (n==7 and q in first):
                split,pose,s=itinerary.readout(n,itinerary.actual(w,t))
                assert split==d and pose==(r["x"],r["y"],r["heading"])
                assert s==target.cycle(w,r["B"]) and itinerary.compile_word(s,len(w))==w
                if n==7 and q in first:assert itinerary.compile_word(s)==w
            decoded.append(r)
        name=f"Orders{n}"
        verify_lean(name,combined.assemble(BASE,n),("every_order",))
        mods.add(name)
        print(f"{count} orders at {size} letters, period {80*n-68}.",flush=True)
    caps=read_rows(BASE/"bounds.csv")
    assert len(caps)==36 and max(int(c["B"]) for c in caps)==134
    all_words=set()
    for i,r in enumerate(caps):
        assert int(r["order"])==i and any(all(q[k]==v for k,v in r.items()) for q in rows)
        name,source=proofs.uniform(r)
        verify_lean(name,source,("bounded","every"))
        mods.add(name)
        prefix,t,d=target.lookup(7,splits[i])
        assert prefix==target.cycle(r["rule"],int(r["B"])) and target.threshold(prefix)==len(prefix)
        assert t==int(r["time"]) and d==tuple(int(r[k]) for k in "abc")
        src=target.cycle(prefix+"L"*len(prefix),134)
        for j in range(256):
            bits=format(j,"08b").translate(str.maketrans("01","LR"))
            w=itinerary.carry(src,bits)
            assert len(w)==143 and w[134:-1]==bits and primitive(w)==w and w.startswith(prefix)
            all_words.add(w)
    assert len(all_words)==36*256
    for bad in ("R","L"*16):
        try:itinerary.readout(7,bad)
        except ValueError:pass
        else:raise AssertionError("Invalid trajectory accepted")
    assert len(mods)==166 and {p.stem for p in BASE.glob("*.lean")}==mods
    assert sorted(mods)==(BASE/"modules.txt").read_text().splitlines()
    assert sorted("replaying "+m for m in mods)==sorted((BASE/"kernel.txt").read_text().splitlines())
    if blank:
        with tempfile.TemporaryDirectory() as d:replay_all(Path(d),decoded)
    if raw:
        for f in ("screen.csv","proposals.csv","boundary.csv"):
            assert (raw/f).read_bytes()==(BASE/f).read_bytes()
    print("122 blank witnesses, 166 proof modules and all 9,216 length-143 examples checked.")


if __name__=="__main__":
    if not __debug__:raise SystemExit("Enable Python assertions")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blank",action="store_true")
    parser.add_argument("--raw",type=Path)
    args=parser.parse_args()
    check(args.blank,args.raw)
