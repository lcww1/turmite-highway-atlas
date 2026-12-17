"""Verify the 116 period-412 rules, their evidence and the combined proof inputs."""
import argparse
from collections import Counter
from pathlib import Path
import subprocess,sys,tempfile
from verify_extensions import record,replay,window,ROOT,shape_word,digest
from verify_shapes import read_rows
from verify_family24 import SID
from shape_geometry import primitive

BASE=ROOT/"data/family-24/period-412"
OLD=BASE.parent/"realisation"
sys.path[:0]=[str(BASE),str(OLD)]
import target, six, prefix_table
import proofs, combined, choose412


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


def check_inputs():
    allgrids=[]
    for d in six.splits:
        g=target.history(6,d)
        assert (g[0,0],g[-3,-4])==(4,29)
        assert d==(18-g[-4,-3],19-g[-2,-5],4-g[3,-3])
        assert all(-5<=x<=4 and target.zone(x,y) for x,y in g)
        allgrids.extend(" ".join(str(g[x,x+k]) for x in range(-5,6)) for k in range(-6,7))
    assert (BASE/"targets.txt").read_text().splitlines()==allgrids
    screen=read_rows(BASE/"screen.csv")
    assert [int(x["length"]) for x in screen]==list(range(51,56))
    for row in screen:
        n=int(row["length"])
        assert int(row["clocks"])==(400000 if n==55 else 200000)
        assert int(row["tested"])==2**(n-33)-(n==54)
        assert int(row["extra_hits"])==0
    assert sum(int(r["tested"]) for r in screen)==8126463
    assert sum(int(r["sparse_reruns"]) for r in screen)==20762
    hits=read_rows(BASE/"hits.csv")
    assert len(hits)==len(set(x["rule"] for x in hits))==116
    assert Counter(len(h["rule"]) for h in hits)=={int(x["length"]):int(x["confirmed"]) for x in screen}
    return {r["rule"]:r for r in hits}


def replay_all(tmp,rows):
    for cc,std,file,name in [("cc","c11","check_window.c","forward"),("c++","c++17","replay.cpp","replay")]:
        subprocess.run([cc,"-O3","-DWIDE_TAPE","-std="+std,ROOT/"tools"/file,"-o",tmp/name],check=True)
    subprocess.run(["c++","-std=c++17","-O3",OLD/"usage.cpp","-o",tmp/"usage"],check=True)
    raw=subprocess.check_output([tmp/"usage"],input="".join(f"{r['rule']} {r['time']}\n" for r in rows),text=True)
    output=raw.split("end\n")
    assert output[-1]==""
    for r,response in zip(rows,output[:-1],strict=True):
        d=tuple(r[k] for k in "abc")
        computed=prefix_table.one(6,d,r["rule"],r["time"],"period412",response)
        assert all(r[k]==v for k,v in computed.items())
        replay(r,BASE/("Small"+str(r["length"])+"x"+str(r["path"])),tmp)


def check(blank=False,raw=None):
    hits=check_inputs()
    original={r["traversal_id"] for r in read_rows(OLD/"six.csv")}
    assert len(original)==6
    turns=six.cycles()
    assert all(turns[i]==six.first(six.splits[i])+six.first(six.splits[29-i]) for i in range(30))
    ids={digest(shape_word(s)):min(i,29-i) for i,s in enumerate(turns)}
    assert len(ids)==15 and original<=set(ids)
    rows=read_rows(BASE/"witnesses.csv")
    assert len(rows)==116
    modules={"Readout","AllFifteen"}
    fresh=set()
    decoded=[]
    for q in rows:
        name,source=proofs.blank(q)
        verify_lean(name,source,("primitive","aligned","entered","traversal","least"))
        modules.add(name)
        r={k:v if k in ("source","rule","shape_id","traversal_id") else int(v) for k,v in q.items()}
        d=tuple(r[k] for k in "abc")
        w=r["rule"]
        h=hits.pop(w)
        assert len(w)==r["length"] and primitive(w)==w and w.startswith(target.prefix(6))
        assert r["time"]==r["certified_from"]< (400000 if len(w)==55 else 200000)
        assert all(int(h[k])==r[k] for k in ("time","x","y","heading"))
        assert d==six.splits[int(h["index"])]
        assert r["order"]==ids[r["traversal_id"]]==six.splits.index(target.key(6,d))
        assert r["period"]==412 and r["shape_id"]==SID
        assert r["B"]==max(33,r["peak"]) and r["threshold"]==target.threshold(target.cycle(w,r["B"]))
        path=BASE/name
        trace,word=record(r,path/"trace.csv")
        assert window(r,path,trace)==(r["path"]-1,r["full"]+1236)
        assert (word+word).find(turns[int(h["index"])])==(r["time"]-r["full"])%412
        assert (path/"plate.png").read_bytes().startswith(b"\x89PNG\r\n\x1a\n")
        if r["traversal_id"] not in original:fresh.add(r["order"])
        decoded.append(r)
    assert sum(r["order"] in fresh for r in decoded)==74
    assert not hits and fresh=={0,1,2,6,8,10,12,13,14}
    if blank:
        with tempfile.TemporaryDirectory() as d:replay_all(Path(d),decoded)
    fixed,caps=choose412.choose(BASE)
    assert fixed==read_rows(BASE/"fixed.csv") and caps==read_rows(BASE/"bounds.csv")
    assert all(target.key(6,tuple(int(r[j]) for j in "abc"))==six.splits[i] for i,r in enumerate(fixed))
    assert len({r["traversal_id"] for r in fixed})==15 and max(int(r["B"]) for r in caps)==108
    for r,f in zip(caps,fixed,strict=True):
        name,source=proofs.uniform(r)
        modules.add(name)
        verify_lean(name,source,("bounded","every"))
        d=tuple(int(r[k]) for k in "abc")
        assert target.key(6,d)==target.key(6,tuple(int(f[k]) for k in "abc"))
        prefix,t,first=target.lookup(6,d)
        assert len(prefix)==int(r["B"]) and target.key(6,first)==target.key(6,d)
        assert primitive(target.extend(prefix,108))==target.extend(prefix,108)
        assert target.lookup(6,d,55)[0]==f["rule"]
    verify_lean("AllFifteen",combined.assemble(BASE),("every_order",))
    verify_lean("Readout",None,("decode",))
    assert len(modules)==133
    assert {p.stem for p in BASE.glob("*.lean")}==modules
    assert set((BASE/"kernel.txt").read_text().splitlines())=={"replaying "+m for m in modules}
    if raw:
        for f in ("screen.csv","hits.csv"):
            assert (raw/f).read_bytes()==(BASE/f).read_bytes()
    print("All 15 orders and nine additions checked. 116 witnesses, a common length of 55 and all lengths from 108.")


if __name__=="__main__":
    if not __debug__:raise SystemExit("Enable Python assertions")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blank",action="store_true")
    parser.add_argument("--raw",type=Path)
    args=parser.parse_args()
    check(args.blank,args.raw)
