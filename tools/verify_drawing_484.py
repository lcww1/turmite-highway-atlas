"""Check the two nine-letter rules and the long volunteer example."""
from collections import Counter
from hashlib import sha256
import argparse
import json
from pathlib import Path
import tempfile

from drawing_484 import DATA, DIR, paths, bands, edges
from scan_shape_sources import requirements, compatible, volunteer_word
from shape_geometry import MIRROR
from verify_extensions import record, window, compile_walkers, replay
from verify_nine import cases
from verify_shapes import common_strip_match


def longest(a,b):
    """Longest common cyclic factor over all start pairs, without reversal of time."""
    n = len(a)
    assert len(b)==n
    best = 0
    for offset in range(n):
        run = 0
        for i in range(2*n-1):
            run = run+1 if a[i%n] == b[(i+offset)%n] else 0
            best = max(run,best)
    return min(best,n)


def check(tmp, all_blank):
    info = json.loads((DIR/"comparison.json").read_text())
    a,b = info["rules"]
    c = info["volunteer"]
    assert a == next(r for r in cases() if r["period"]==484)
    assert c["rule"] == volunteer_word(210657071)
    assert a["shape_id"]==b["shape_id"]==c["shape_id"]
    assert len({r["traversal_id"] for r in (a,b,c)})==3
    turns = []
    for r,folder in [(a,DATA/"nine"/a["rule"]), (b,DIR/b["rule"]), (c,DIR/"210657071")]:
        path = folder/"trace.csv"
        if r is not c:
            assert path.read_bytes()==(DATA/"traces"/(r["rule"]+".csv")).read_bytes()
        assert sha256(path.read_bytes()).hexdigest()==r["trace_sha256"]
        if "window_sha256" in r:
            assert sha256((folder/"window.csv").read_bytes()).hexdigest()==r["window_sha256"]
        trace,t = record(r,path)
        turns.append(t)
        window(r,folder,trace)
        if tmp and (r is not a or all_blank):
            replay(r,folder,tmp)
    x,y,z = turns
    assert (y[309:]+y[:309]).translate(MIRROR)==info["seed"]["turns"]
    assert common_strip_match(x,y) and common_strip_match(x,z)
    # k consecutive directions entail k-1 internal turns. The first direction
    # can be brought into alignment by a quarter rotation, with optional reflection.
    assert (longest(x,z),longest(x,z.translate(MIRROR)))==(8,241)
    left,right,other = paths()
    assert all(q[0]==(0,0) and q[-1]==(2,2) for q in [left,right,other])
    assert left[:243]==right[:243] and left[242]==(1,1)
    assert (left[243],right[243])==((1,0),(1,2))
    assert next(k for k in range(243,485) if left[k]==right[k])==257
    assert Counter(edges(left))==Counter(edges(right))
    def counts(q):
        return Counter((x%2,y-x,u-x,v-y) for (x,y),(u,v) in zip(q,q[1:]))
    assert counts(left)==counts(right) and len(counts(left))==72
    assert bands(left)==bands(right)
    diff = [v-u for u,v in zip(bands(left),bands(other))]
    assert (2*sum(k!=0 for k in diff),2*sum(max(k,0) for k in diff),2*sum(min(k,0) for k in diff))==(28,72,-68)
    assert info["numbered"]["455"]["id"]==53
    assert info["numbered"]["210657071"]["id"]==9090
    keys = {}
    for r,t in [(a,x),(b,y)]:
        pref,_ = requirements(t,r["rule"])
        desc = json.loads((DIR/(r["rule"]+"-descriptors.json")).read_text())
        for i,p,major,minor,w in desc["highways.csv.gz"]:
            k,rem = divmod(p,r["period"])
            assert k and not rem and major==minor==2*k and 4*abs(w)==abs(t.count("R")-t.count("L"))*k
            keys[i] = (pref,r["period"])
    for date,m in json.loads((DIR/"maps.json").read_text()).items():
        selected = [[i,n,volunteer_word(n)] for i,n in m["records"] if compatible(volunteer_word(n),keys[i][0])]
        assert selected==m["compatible"]
        assert [n for i,n,s in selected if keys[i][1]==484]==([] if date=="2023-06-27" else [210657071])
    print("Three orders, one drawing, identical directed counts at period 484, longest match 242 moves.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blank", action="store_true", help="Rerun both walkers for the 488-move and volunteer traces")
    parser.add_argument("--all-blank", action="store_true", help="Include the 61-billion-move prefix twice as well")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp) if args.blank or args.all_blank else None
        if tmp:
            compile_walkers(tmp)
        check(tmp,args.all_blank)
