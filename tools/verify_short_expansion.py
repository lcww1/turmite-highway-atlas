"""Check the last eight shorter drawings and two matches at length sixteen."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from verify_expansion13 import DATA, check_witnesses
from verify_extensions import record, window
from verify_shapes import read_rows, common_strip_match
from verify_sweep import check_period, picture


def check(seeds):
    directory = DATA/"expansion-short"
    members = read_rows(directory/"members.csv")
    witnesses = read_rows(directory/"witnesses.csv")
    atlas = {r["rule"]:r for r in read_rows(DATA/"shape-members.csv")}
    proofs = {a["rule"]:a for a in json.loads((DATA/"proof-records.json").read_text()) if a.get("edition")=="v1.34.0"}
    assert len(members)==len({r["shape_id"] for r in members})==len(proofs)==10
    assert len(witnesses)==10 and len({a["shape_id"] for a in witnesses})==4
    assert sum(int(r["same_order"]) for r in members)==3
    assert sum(int(r["period"]) for r in members)==5746
    earlier = {r["shape_id"]:w for w,r in atlas.items() if w not in proofs}
    drawn = {}
    for a in members:
        w,s = a["rule"],a["sheet"]
        src = DATA/s
        row = read_rows(src/"certificates.csv")[int(a["source_line"])-2]
        assert all(row[k]==a[k] for k in ("rule","period","shape_id","traversal_id"))
        r = {**row,**{k:int(row[k]) for k in ("period","path","pose","full","dx","dy")}}
        f = DATA/"traces"/(w+".csv")
        tr,t = record(r,f)
        if s=="sweep":
            check_period(row)
            assert f.read_bytes()==(src/(w+".csv")).read_bytes()
        else:
            assert f.read_bytes()==(src/w/"trace.csv").read_bytes()
            window(r,src/w,tr)
        assert sha256(f.read_bytes()).hexdigest()==proofs[w]["trace_sha256"]
        assert proofs[w]["certified_from"]==int(row.get("physical_stop",row.get("certified_from")))
        for k in ("path","pose","full"):
            assert row[k]==atlas[w][k+"_onset"]
        for k in ("shape_id","traversal_id","dx","dy"):
            assert row[k]==atlas[w][k]
        sid = row["shape_id"]
        drawn[sid] = t
        assert (sid in earlier)==bool(int(a["already_indexed"]))
        if sid in earlier:
            v = earlier[sid]
            assert len(v)==16
            other = "".join(v[int(q["read"])] for q in read_rows(DATA/"traces"/(v+".csv")))
            assert common_strip_match(t,other) and atlas[v]["traversal_id"]!=row["traversal_id"]
        matches = [m for m in witnesses if m["shape_id"]==sid]
        same = [m for m in matches if m["traversal_id"]==row["traversal_id"]]
        assert bool(a["witness_line"])==bool(matches)
        assert bool(int(a["same_order"]))==bool(same)
        if matches:
            assert witnesses[int(a["witness_line"])-2] in (same or matches)
    assert len(set(drawn)-set(earlier))==8
    check_witnesses(witnesses,drawn,seeds)
    indexed = {a["shape_id"] for a in atlas.values()}
    for sheet in ("nine","ten","eleven","sweep","thirteen","fourteen","fifteen","sixteen"):
        rows = read_rows(DATA/sheet/"certificates.csv")
        outside = [a for a in rows if a["shape_id"] not in indexed]
        # v1.36.0 added a standalone plate after the v1.34.0 index closed.
        assert [a["rule"] for a in outside] == (["LRRLRLLR"] if sheet=="sweep" else [])
        for a in outside:
            points = check_period(a)
            assert (DATA/sheet/(a["rule"]+".svg")).read_text()==picture(a["rule"],points)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seeds",type=Path,help="Pinned McNamara seeds.tsv")
    check(parser.parse_args().seeds)
    print("10 cards, 8 added drawings, 2 shared drawings and 5,746 departures checked.")
