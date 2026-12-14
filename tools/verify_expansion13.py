"""Verify the 72 additions, all 109 plate traces and the independent geometry matches."""
import argparse
import csv
import gzip
import json
from pathlib import Path
import zipfile

from compact_periods import LONG, compact
from build_shape_index import draw_id, digest
from shape_geometry import edge_pattern, shape_word
from verify_extensions import record
from verify_nine import cases
from verify_shapes import common_strip_match, read_rows

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT/"data"



def check(seeds, length=13):
    assert length in (13,14,15,16)
    if length==13:
        sheet,other,edition = "thirteen","fourteen","v1.25.0"
        drawings,words,orders,steps,evidence,prior,equal = 72,109,105,117174,169,34,13
        linked,shared,matched = 107,32,40
    elif length==14:
        sheet,other,edition = "fourteen","fifteen","v1.28.0"
        drawings,words,orders,steps,evidence,prior,equal = 111,132,128,153908,34,19,7
        linked,shared,matched = 81,44,42
    elif length==15:
        sheet,other,edition = "fifteen","sixteen","v1.31.0"
        drawings,words,orders,steps,evidence,prior,equal = 154,174,172,36041422,455,25,1
        linked,shared,matched = 125,61,51
    else:
        sheet,edition = "sixteen","v1.33.0"
        drawings,words,orders,steps,evidence,prior,equal = 224,249,247,452624,50,10,0
    added = DATA/f"expansion-{length}"
    members = read_rows(added/"members.csv")
    include = {a["rule"] for a in members}
    ids = {a["shape_id"] for a in members}
    assert len(ids)==drawings and len(members)==len(include)==words
    assert len({r["traversal_id"] for r in members})==orders
    source = {a["rule"]:a for a in cases(DATA/sheet/"certificates.csv")}
    atlas = {r["rule"]:r for r in read_rows(DATA/"shape-members.csv")}
    proofs = {r["rule"]:r for r in json.loads((DATA/"proof-records.json").read_text())
              if r.get("edition")==edition}
    if length==15:
        companion, = [w for w in LONG if len(w)==16]
        compact(companion)
        a = LONG[companion]
        assert a["trace_sha256"]==proofs.pop(companion)["trace_sha256"]
        assert all(atlas[companion][k]==a[k] for k in ("shape_id","traversal_id"))
        assert a["shape_id"] not in ids
    assert set(proofs)==include
    assert {a["rule"] for a in source.values() if a["shape_id"] in ids}==include
    assert {a["shape_id"] for a in source.values()}<={r["shape_id"] for r in atlas.values()}
    assert sum(source[w]["period"] for w in include)==steps
    drawn = {}
    witnesses = read_rows(added/"witnesses.csv")
    assert len(witnesses)==evidence and len({r["shape_id"] for r in witnesses})==prior
    with zipfile.ZipFile(DATA/sheet/"evidence.zip") as archive:
        for item in members:
            w = item["rule"]
            a = source[w]
            assert all(item[k]==a[k]==atlas[w][k] for k in ("shape_id","traversal_id"))
            assert int(item["period"])==a["period"]==int(atlas[w]["least_period"])
            assert a["trace_sha256"]==proofs[w]["trace_sha256"]
            assert a["certified_from"]==proofs[w]["certified_from"]
            for k in ("path","pose","full"):
                assert a[k]==int(atlas[w][k+"_onset"])
            if w in LONG:
                compact(w)
                assert not item["witness_line"] and item["same_order"]=="0"
                assert sum(r["shape_id"]==a["shape_id"] for r in members)==1
                assert not any(r["shape_id"]==a["shape_id"] for r in witnesses)
                continue
            file = DATA/"traces"/(w+".csv")
            assert file.read_bytes()==archive.read(w+"/trace.csv")
            _,t = record(a,file)
            ref = drawn.setdefault(a["shape_id"],t)
            if ref!=t:
                assert common_strip_match(ref,t)
            candidates = [r for r in witnesses if r["shape_id"]==a["shape_id"]]
            same = [r for r in candidates if r["traversal_id"]==a["traversal_id"]]
            assert bool(int(item["same_order"]))==bool(same)
            assert bool(item["witness_line"])==bool(candidates)
            if candidates:
                assert witnesses[int(item["witness_line"])-2] in (same or candidates)
    assert len({r["traversal_id"] for r in members if r["same_order"]=="1"})==equal
    check_witnesses(witnesses,drawn,seeds)
    if length==16:
        assert len({r["shape_id"] for r in source.values()})==434
        pages = (ROOT/"shapes.html").read_text()
        assert pages.count('data-sheet16="1"')==434 and pages.count('data-set="16"')==224
        assert all("sixteen.html#"+w in (ROOT/"shapes"/(atlas[w]["shape_id"][:20]+".html")).read_text()
                   for w in include)
        return
    matches = [a for a in cases(DATA/other/"certificates.csv") if a["shape_id"] in ids]
    assert len(matches)==linked and len({a["shape_id"] for a in matches})==shared
    assert sum(a["traversal_id"] in {r["traversal_id"] for r in members} for a in matches)==matched
    with zipfile.ZipFile(DATA/other/"evidence.zip") as archive:
        for a in matches:
            w = a["rule"]
            rows = csv.DictReader(archive.read(w+"/trace.csv").decode().splitlines())
            t = "".join(w[int(q["read"])] for q in rows)
            assert common_strip_match(drawn[a["shape_id"]],t)
            assert digest(shape_word(t))==a["traversal_id"]
            page = ROOT/"shapes"/(a["shape_id"][:20]+".html")
            assert other+".html#"+w in page.read_text()


def check_witnesses(witnesses,drawn,seeds):
    samples = {}
    for name in {r["source"] for r in witnesses} - {"seeds.tsv","nine/certificates.csv","ten/certificates.csv","sweep/certificates.csv"}:
        with gzip.open(DATA/"shape-review"/name,"rt") as f:
            samples[name] = list(csv.DictReader(f))
    if seeds:
        with seeds.open() as f:
            source_rows = list(csv.DictReader(f,delimiter="\t"))
    for a in witnesses:
        if a["source"]=="seeds.tsv":
            t = a["turns"]
            if seeds:
                row = source_rows[int(a["line"])-2]
                assert (row["rule"],row["highway_word"])==(a["word"],t)
        elif a["source"] in ("nine/certificates.csv","ten/certificates.csv","sweep/certificates.csv"):
            row = read_rows(DATA/a["source"])[int(a["line"])-2]
            assert row["rule"]==a["word"]
            steps_file = (DATA/a["source"]).parent/a["word"]/"trace.csv"
            if a["source"]=="sweep/certificates.csv":
                steps_file = DATA/"sweep"/(a["word"]+".csv")
            t = "".join(a["word"][int(q["read"])] for q in read_rows(steps_file))
            assert t==a["turns"]
        else:
            row = samples[a["source"]][int(a["line"])-2]
            assert (row["number"],row["word"])==(a["number"],a["word"])
            t = row["turns"]
        assert int(a["period"])==len(t)
        assert digest(shape_word(t))==a["traversal_id"]
        assert draw_id(edge_pattern(t))==a["shape_id"]
        assert common_strip_match(drawn[a["shape_id"]],t)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seeds",type=Path,help="Compare saved cycles with McNamara's pinned seeds.tsv")
    check(parser.parse_args().seeds)
    print("72 drawings, 109 rules, 169 comparison records and 107 fourteen-letter matches checked.")
