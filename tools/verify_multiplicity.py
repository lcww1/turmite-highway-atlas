"""Replay each delayed rule change and certify both infinite continuations."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import subprocess, sys, tempfile
from pathlib import Path

from shape_geometry import DELTAS, primitive
from verify_exceptions import exceptional
from verify_extensions import record, replay, window, ROOT
from verify_family24 import SID
from verify_shapes import read_rows

BASE = Path(__file__).resolve().parents[1]/"data"/"family-24"
FOLDER = BASE/"multiplicity"
sys.path.insert(0,str(FOLDER))
from carriers import tasks, HEADER, LIMITS
ORDERS = [r["turns"] for r in read_rows(BASE/"splits.csv")]
SOURCE = {r["rule"]: r for r in read_rows(BASE/"selection"/"rules.csv")}


def advance(word, state, count, log=None):
    x,y,h,g = state
    moves = []
    for i in range(count):
        v = g.get((x,y),0)
        if log is not None and v>=27:
            log.append((i,v,x,y,h))
        turn = word[v]
        moves.append(turn)
        g[x,y] = (v+1)%len(word)
        h = (h+(1 if turn=="R" else -1))%4
        x += DELTAS[h][0]
        y += DELTAS[h][1]
    return (x,y,h,g),"".join(moves)


def certificate(word,state,order):
    """Compare every forward ray to the translated tape, including blank tails."""
    x,y,h,g = state
    after = g.copy()
    X,Y,H = x,y,h
    touched = set()
    directions = ""
    for turn in ORDERS[order]:
        v = after.get((X,Y),0)
        assert v<=26 and word[v]==turn
        touched.add((X,Y))
        after[X,Y] = (v+1)%46
        H = (H+(1 if turn=="R" else -1))%4
        directions += str(H)
        X += DELTAS[H][0]
        Y += DELTAS[H][1]
    dx,dy = X-x,Y-y
    assert h==H and abs(dx)==abs(dy)==2
    assert len(directions)==332 and directions not in (directions*2)[1:-1]
    left,right = min(p[0] for p in after),max(p[0] for p in after)
    checks = 0
    for a,b in sorted(touched):
        while left<=a<=right:
            assert g.get((a,b),0)==after.get((a+dx,b+dy),0)
            checks += 1
            a,b = a+dx,b+dy
    return dx,dy,checks


def witness(ref,alt,at,dest):
    r = SOURCE[ref]
    c = int(r["c"])
    assert len(ref)==len(alt)==46 and set(alt)==set("LR")
    assert ref[:29]==alt[:29] and c!=dest
    # Verify the full unmodified prefix through a certified periodic phase.
    log = []
    end = int(r["certified_from"])
    _,turns = advance(ref,(0,0,0,{}),end+664,log)
    aligned = turns.index(ORDERS[c],end)
    state,_ = advance(ref,(0,0,0,{}),aligned)
    certificate(ref,state,c)
    assert turns[aligned:aligned+332]==ORDERS[c]
    switch,v,x,y,h = next(p for p in reversed(log) if p[1]>=29)
    last27 = log[-1][0]
    assert ref[v]!=alt[v] and switch<aligned and last27<aligned
    assert next(p for p in log if p[1]>=29)==(1614,29,-1,-3,0)
    before,_ = advance(ref,(0,0,0,{}),switch)
    assert before[:3]==(x,y,h) and before[3][x,y]==v
    assert at>=switch
    state,_ = advance(alt,before,at-switch)
    dx,dy,checks = certificate(alt,state,dest)
    return dict(c=c,rule=ref,path=int(r["path"]),last27=last27,switch=switch,read=v,
                x=x,y=y,heading=h,old=ref[v],new=alt[v],replacement=alt,destination=dest,
                witness=at,dx=dx,dy=dy,comparisons=checks)


def verify_switches():
    cases = read_rows(FOLDER/"switches.csv")
    assert [r["c"] for r in cases]==list("0123")
    for r in cases:
        a = witness(r["rule"],r["replacement"],int(r["witness"]),int(r["destination"]))
        assert {k:str(v) for k,v in a.items()}==r
        assert 0<a["path"]-a["switch"] and a["path"]==int(SOURCE[r["rule"]]["path"])


def verify_survey(raw):
    rows = read_rows(FOLDER/"survey.csv")
    assert len(rows)==1567
    counts = Counter()
    results = {}
    for (n,i,w),r in zip(tasks(),rows,strict=True):
        if raw:
            line = ",".join(r[k] for k in HEADER.split(","))+"\n"
            assert (raw/f"{n}-{i}.txt").read_text()==line
        z = {k:int(v) for k,v in r.items()}
        assert (z["n"],z["index"],z["length"],z["limit"])==(n,i,len(w),LIMITS[n])
        assert primitive(w)==w
        assert (w*6)[:6*n-3]==(("L"*(n-2)+"RL")*6)[:6*n-3]
        assert not z["boundary"] and z["right"]<=LIMITS[n]+58
        proof = z["period"]
        if proof:
            assert abs(z["dx"])==abs(z["dy"])==2 and z["checks"]>0
            assert (z["rights"],proof)==((58,80*n-68) if z["matches"] else (42,56*n-52))
        else:
            assert z["right"]==LIMITS[n]+58
        assert 0<=z["matches"]<=z["markers"] and (z["best"]==58)==bool(z["matches"])
        if i==0:
            assert len(w)==n and z["matches"]
        elif z["matches"]:
            assert proof==80*n-68
            results[n,i] = w,z
        counts[n,proof]+=1
    assert len(results)==5 and sum(v for (n,p),v in counts.items() if p==56*n-52)==816
    assert sum(v for (n,p),v in counts.items() if not p)==746
    return results


def verify_rules(results,blank):
    known = {r["traversal_id"] for f in [BASE.parent/"shape-members.csv",BASE/"walks.csv",
             BASE.parent/"single-right"/"exceptions"/"certificates.csv"] for r in read_rows(f)}
    recorded = set()
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        if blank:
            for compiler,std,file,name in [("cc","c11","check_window.c","forward"),("c++","c++17","replay.cpp","replay")]:
                subprocess.run([compiler,"-O3","-DWIDE_TAPE","-std="+std,ROOT/"tools"/file,"-o",tmp/name],check=True)
        todo = []
        for row in read_rows(FOLDER/"rules.csv"):
            r = {k:v if k in ("rule","shape_id","traversal_id") or k.endswith("_sha256") else int(v)
                 for k,v in row.items()}
            n,i = r["n"],r["index"]
            w,s = results.pop((n,i))
            assert (w,len(w))==(r["rule"],r["length"])
            assert all(r[k]==s[k] for k in ("a","b","c","dx","dy","period"))
            assert r["first_match"]==s["clock"] and r["certified_from"]==s["clock"]+3*r["period"]
            assert r["shape_id"]==SID and r["traversal_id"] not in known
            assert r["traversal_id"] not in recorded
            recorded.add(r["traversal_id"])
            a,b,c = (r[k] for k in "abc")
            f = n-5-a,n-4-b,n-2-c
            assert f==tuple(r[k] for k in "ABC") and min(a,b,c,*f)>=0
            first,second = exceptional(n,(a,b,c)),exceptional(n,f)
            assert (len(first),len(second))==(r["first"],r["second"])
            folder = FOLDER/f"{n}-{i}"
            trace,t = record(r,folder/"trace.csv")
            q = r["phase"]
            assert q==(s["clock"]-r["full"])%r["period"]
            assert t[q:]+t[:q]==first+second
            assert window(r,folder,trace)==(r["path"]-1,r["full"]+4*r["period"])
            for file in ["trace.csv","window.csv","plate.png"]:
                assert sha256((folder/file).read_bytes()).hexdigest()==r[file.split(".")[0]+"_sha256"]
            todo.append((r,folder,tmp))
        assert not results
        if blank:
            with ThreadPoolExecutor(3) as pool:
                jobs = [pool.submit(replay,*item) for item in reversed(todo)]
                for job in jobs:
                    job.result()


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blank",action="store_true")
    parser.add_argument("--survey",type=Path)
    args = parser.parse_args()
    verify_switches()
    verify_rules(verify_survey(args.survey),args.blank)
    print("Four exact switch cutoffs, 1,567 candidates and five distinct blank-start orders checked.")
