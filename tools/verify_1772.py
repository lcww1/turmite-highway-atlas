"""Compare the 1,772-move examples with three shorter walks over equal distances."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import tempfile

from drawing_1772 import comparison, DATA, WORD
from scan_shape_sources import requirements, compatible, volunteer_word
from shape_geometry import edge_pattern
from verify import records
from verify_extensions import compile_walkers, record, replay, table, window
from verify_nine import cases
from verify_shapes import common_strip_match


def verify(tmp):
    d = DATA/"period-1772"
    info = json.loads((d/"review.json").read_text())
    a,b = info["record"],info["example"]
    assert a == next(r for r in cases(DATA/"ten/certificates.csv") if r["rule"]==WORD)
    assert b["rule"]==volunteer_word(363340096)
    assert a["period"]==b["period"]==1772
    assert (DATA/"ten"/WORD/"trace.csv").read_bytes()==(DATA/"traces"/(WORD+".csv")).read_bytes()
    orders = []
    for r,f in [(a,DATA/"ten"/WORD),(b,d/"363340096")]:
        trace,t = record(r,f/"trace.csv")
        orders.append(t)
        window(r,f,trace)
        for key in ("trace","window"):
            assert sha256((f/(key+".csv")).read_bytes()).hexdigest()==r[key+"_sha256"]
        assert t.count("R")-t.count("L")==-884 and abs(r["dx"])==abs(r["dy"])==6
        if tmp:
            replay(r,f,tmp)
    x,y = orders
    assert len(edge_pattern(x)[2])==36 and len(edge_pattern(y)[2])==24
    assert not common_strip_match(x,y)
    for word,t in [("LLLLRLRRL",x),("LLLRRRLLL",x),("LLLRL",y)]:
        source = "".join(word[c] for _,_,_,_,c in table(DATA/"traces"/(word+".csv")))
        assert common_strip_match(t,source)
    screen = info["screen"]
    pref, hist = requirements(x,WORD)
    assert pref==screen["prefix"] and hist==screen["histogram"]
    assert not compatible(b["rule"],pref)
    assert [r["rule"] for r in records(DATA/"coverage/rules.csv") if compatible(r["rule"],pref)]==[WORD]
    assert requirements(y,b["rule"])[1]==json.loads(screen["candidate_hist"][5])
    assert screen["highways.csv.gz"]==[[860502,1772,6,6,-221]]
    assert screen["candidate_hist"][6]=="860502"
    assert screen["cycles"]==[]
    for date,r in info["maps"].items():
        assert r["examples"]==([] if date=="2023-06-27" else [[363340096,b["rule"]]])
    first,second,full = comparison()
    assert [2*sum(k) for k in (first,second,full)]==[1452,1464,1772]
    for counts,changes in [(first,(416,96)),(second,(428,120))]:
        delta = [2*(u-v) for u,v in zip(full,counts)]
        assert (sum(max(0,d) for d in delta),-sum(min(0,d) for d in delta))==changes
    print("Two periods of 1,772, different drawings, all 18 crossing pairs and both shorter orders checked.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blank",action="store_true",help="Reproduce both C++ and C walks for each rule")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp) if args.blank else None
        if tmp:
            compile_walkers(tmp)
        verify(tmp)
