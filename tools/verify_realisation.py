"""Check the blank-carrier edition. A fresh Lean build is described in REALISATION.md."""
import argparse
from collections import Counter,defaultdict
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys
import tempfile
from verify_extensions import ROOT, record, replay, window, table
from verify_exceptions import exceptional
from verify_family24 import SID
from verify_shapes import read_rows
from shape_geometry import DELTAS, primitive, vertices
from verify_selection import zone, seed

HERE=ROOT/"data"/"family-24"/"realisation"
sys.path.insert(0,str(HERE))
import parts,small,target,six,prefix_table,compact


def lean(name):
    code=(HERE/(name+".lean")).read_text()
    assert all(x not in code for x in ("sorry","admit","native_decide","axiom "))
    transcript=(HERE/(name+".txt")).read_text()
    for th in ("entered","traversal","least"):
        assert f"'{name}.{th}' depends on axioms: [propext, Classical.choice, Quot.sound]" in transcript
    assert "error:" not in transcript
    return code


def chains(proposals):
    segments=read_rows(HERE/"segments.csv")
    assert len(segments)==517 and sum(int(z["blocks"]) for z in segments)==16443
    total=0
    for m,k,w,a in parts.data(HERE.parent/"multiplicity"):
        code=lean("Carrier"+str(m))
        t,x,y,h,bot,top,_,_=map(int,(HERE/f"frame{m}.txt").read_text().split())
        assert t==int(a["certified_from"])
        assert f"def rs : List Nat := {[i for i,b in enumerate(w) if b=='R']}" in code
        assert f"def schedule := 0x{parts.table(w):x}" in code
        assert f"({x},{y}),.{['west','north','east','south'][h]}" in code
        assert "⟨"+",".join(a[j] for j in "abcABC")+",rfl,rfl,rfl⟩" in code
        assert f"Lift.Entry rule {t} frame split" in code
        assert f"Carrier.Chain {m} schedule {k} (start {parts.OFF[m]})" in code
        assert f"({t}+i)) {a['period']} ({a['dx']},{a['dy']})" in code
        group=[s for s in segments if int(s["length"])==m]
        assert f"#join_carrier joined{m} p{m}part {len(group)}" in code
        assert len(group)==(k+parts.STRIDE-1)//parts.STRIDE
        for i,s in enumerate(group):
            start=i*parts.STRIDE
            end=min(k,start+parts.STRIDE)
            assert f"import Parts.C{m}P{i}\n" in code
            assert (i,start,end)==tuple(int(s[j]) for j in ("part","first","after"))
            assert int(s["blocks"])==(end-start+parts.CHUNK-1)//parts.CHUNK
            if i==0:
                assert s["proposal_sha256"]=="blank"
            elif proposals:
                assert parts.digest(proposals/str(m)/f"{i}.txt")==s["proposal_sha256"]
            total+=end-start
    assert total==269349294
    audited=set(s.split()[1] for s in (HERE/"kernel.txt").read_text().splitlines())
    assert len(audited)==13
    for f in ("CarrierSound","CarrierLift","CarrierJoin","CarrierMachine","CarrierParts",
              "FirstLetter","FreeTurn","Reachability","Balance","Completion"):
        assert "TurmiteLean."+f in audited
        assert "sorry" not in (HERE/(f+".lean")).read_text()
    log=(HERE/"audit.txt").read_text()
    assert "sorry" not in log and "finite_criterion" in log and "arbitrarily_long" in log


def raw_check(raw):
    summary=read_rows(HERE/"screen.csv")
    words=Counter(map(len,six.words(50)))
    assert sum(words.values())==262143
    assert {int(r["length"]):int(r["tested"]) for r in summary}==words
    rows=read_rows(HERE/"matches.csv")
    if raw:
        hashes=defaultdict(sha256)
        def lines():
            for f in sorted(raw.glob("*.txt"),key=lambda p:int(p.stem)):
                yield from f.read_text().splitlines()
        subset=[]
        for s,line in zip(six.words(50),lines(),strict=True):
            word,_,score,*_=line.split(",")
            assert s==word
            hashes[len(s)].update((line+"\n").encode())
            if int(score)>=64:
                subset.append(line)
        assert [",".join(r.values()) for r in rows]==subset
        assert {n:h.hexdigest() for n,h in hashes.items()}=={int(r["length"]):r["sha256"] for r in summary}
    known={r["rule"] for r in read_rows(HERE/"six.csv")}
    matched={r["rule"]:r for r in rows if int(r["windows412"])}
    assert len(known)==10 and len(matched)==12 and known<=matched.keys() and len(rows)==3286
    prior=read_rows(HERE.parent/"walks.csv")
    assert all(int(r["period"])!=412 for r in prior)
    misses=set()
    assert all(int(r["best"])>=64 for r in rows)
    for w in matched.keys()-known:
        r=matched[w]
        log=table(HERE/f"miss-{w}.csv")
        t=six.cycles()[int(r["index"])]
        seq="".join(w[z[4]] for z in log)
        misses.add(next(i for i,letter in enumerate(seq) if letter!=t[i%412]))
        assert log[0][0]==int(r["step"]) and seq[:412]==t and len(seq)==2472 and seq!=t*6
        for (i,x,y,h,v),(j,X,Y,H,V) in zip(log,log[1:]):
            assert j==i+1 and H==(h+(1 if w[v]=="R" else -1))%4
            assert (X-x,Y-y)==DELTAS[H]
    assert misses=={576,2276}
    return matched


def groups(matched,blank):
    source={r["rule"]:r for r in read_rows(HERE.parent/"selection"/"rules.csv")}
    jobs=[]
    orders=set()
    for kind in ("six","designs"):
        rows=read_rows(HERE/(kind+".csv"))
        for q in rows:
            name,text=small.script(q)
            assert lean(name)==text
            f=HERE/name
            r={k:v if k in ("rule","source","shape_id","traversal_id") else int(v) for k,v in q.items()}
            n=r.get("n",6)
            w=r["rule"]
            d=tuple(r[v] for v in "abc")
            assert r["shape_id"]==SID and r["period"]==80*n-68 and primitive(w)==w
            trace,turns=record(r,f/"trace.csv")
            assert window(r,f,trace)==(r["path"]-1,r["full"]+3*r["period"])
            assert (f/"plate.png").read_bytes()[:8]==bytes.fromhex("89504e470d0a1a0a")
            t=exceptional(n,d)+exceptional(n,target.flip(n,d))
            if kind=="six":
                a=matched[w]
                assert r["phase"]==(int(a["step"])-r["full"])%412 and six.splits[int(a["index"])]==d
                assert r["first_match"]==int(a["step"])
                orders.add(target.key(6,d))
            else:
                assert n==5 and w==target.extend(target.cycle(r["source"],r["B"]),r["length"])
                old=source[r["source"]]
                assert r["path"]==int(old["path"]) and r["certified_from"]==int(old["certified_from"])
            assert (turns+turns).find(t)==(r["certified_from"]-r["full"])%r["period"]
            jobs.append((r,f))
    assert {(r["length"],r["c"]) for r,_ in jobs if "source" in r}=={(114,3),*((348,j) for j in range(4))}
    if blank:
        with tempfile.TemporaryDirectory() as path:
            p=Path(path)
            for cc,std,file,bin in [("cc","c11","check_window.c","forward"),("c++","c++17","replay.cpp","replay")]:
                subprocess.run([cc,"-O3","-DWIDE_TAPE","-std="+std,ROOT/"tools"/file,"-o",p/bin],check=True)
            for r,f in jobs:
                replay(r,f,p)
            for w in matched.keys()-{r["rule"] for r,f in jobs}:
                t=int(matched[w]["step"])
                out=p/"miss.csv"
                subprocess.run([p/"forward",w,str(t),str(t+2472),"-1",out,p/"unused"],check=True)
                assert out.read_bytes()==(HERE/f"miss-{w}.csv").read_bytes()
    assert len(orders)==6
    return len(orders)


def profiles():
    for case,r in zip(prefix_table.records(),target.load(),strict=True):
        n,d,w,t,src=case
        assert (n,d,w,t,src)==(int(r["n"]),tuple(int(r[v]) for v in "abc"),r["rule"],int(r["time"]),r["source"])
        assert target.key(n,d)==target.key(n,target.flip(n,d))
        g=target.history(n,d)
        assert {k:v%n for k,v in g.items() if v%n}==seed(n,d)
        walk=exceptional(n,d)+exceptional(n,target.flip(n,d))
        expect=Counter()
        for y,x in vertices(walk)[:-1]:
            x,y=x,-y
            while zone(x-2,y-2):
                x-=2
                y-=2
                expect[x,y]+=1
        assert g==expect
        B=int(r["B"])
        assert B==max(6*n-3,int(r["peak"])) and int(r["threshold"])==target.threshold(target.cycle(w,B))
        assert target.cycle(w,6*n-3)==target.prefix(n)
        s,u,a=target.lookup(n,d)
        assert len(s)<=B and target.key(n,a)==target.key(n,d)
        for length in (len(s),len(s)+1,2*len(s)):
            padded=target.extend(s,length)
            assert padded.startswith(s) and primitive(padded)==padded
    assert target.extend("LRLLR",6)=="LRLLRR" and target.threshold("LRLR")==5
    assert target.search(5,(0,1,3),1034) is None
    assert target.search(6,(0,0,4),2112) is None


def compact_certificates():
    rows=compact.cases(HERE)
    rechecked=set(x.split()[1] for x in (HERE/"rechecked.txt").read_text().splitlines())
    assert rechecked=={"AllFour","Carrier389",*(f"Parts.C389P{i}" for i in range(4)),
                       *(f"Order{r['n']}x{r['B']}" for r in rows)}
    assert max(int(r["B"]) for r in rows if r["n"]=="5")==174
    assert max(int(r["B"]) for r in rows if r["n"]=="6")==227
    for r in rows:
        name,source=compact.script(r)
        assert source==(HERE/(name+".lean")).read_text()
        text=(HERE/(name+".txt")).read_text()
        for theorem in ["bounded","every"]:
            assert f"'{name}.{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]" in text
        assert int(r["threshold"])==int(r["B"])
    assert "'AllFour.every_order' depends on axioms: [propext, Classical.choice, Quot.sound]" in (HERE/"AllFour.txt").read_text()


def endpoints():
    items=read_rows(HERE/"six.csv")
    assert items
    import hashlib
    with (HERE/"endpoints.json").open() as fp:
        records=json.load(fp)
    assert len(records)==8
    for n,t,head in [(5,1034,(-1,-3,2)),(6,2112,(-4,0,2)),(7,1645,(-1,-2,1)),(8,1913,(-1,-2,1))]:
        x=y=h=0
        g=Counter()
        w="L"*(n-2)+"RL"
        for k in range(t+2):
            if k<t:assert g[x,y]<6*n-3
            if k==t:assert (x,y,h)==head and g[x,y]==6*n-3
            if k>=t:
                r=records.pop(0)
                cells=sorted([[a,b,c%n] for (a,b),c in g.items() if c%n],key=lambda z:(z[1],z[0]))
                state=dict(format="turmite-golly-state-v1",head=[x,y,h,1],cells=cells,rule=w,step=k)
                code=hashlib.sha256((json.dumps(state,sort_keys=True,separators=(",",":"))+"\n").encode()).hexdigest()
                assert r["rule"]==w and r["step"]==k and r["head"]==state["head"] and r["sha256"]==code
            h=(h+(1 if w[g[x,y]%n]=="R" else -1))%4
            g[x,y]+=1
            x+=DELTAS[h][0]
            y+=DELTAS[h][1]


if __name__=="__main__":
    if not __debug__:raise SystemExit("Enable assertions")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--screen",type=Path)
    p.add_argument("--proposals",type=Path)
    p.add_argument("--blank",action="store_true")
    args=p.parse_args()
    chains(args.proposals)
    compact_certificates()
    profiles()
    endpoints()
    total=groups(raw_check(args.screen),args.blank)
    print(f"Five blank chains, ten uniform length proofs, 8 independent endpoints, five designs and {total} orders at six checked.")
