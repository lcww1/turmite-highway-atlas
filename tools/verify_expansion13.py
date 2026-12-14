"""Verify the 72 additions, all 109 plate traces and the independent geometry matches."""
import argparse
import csv
import gzip
import json
from pathlib import Path
import zipfile

from build_shape_index import draw_id, digest
from shape_geometry import edge_pattern, shape_word
from verify_extensions import record
from verify_nine import cases
from verify_shapes import common_strip_match, read_rows

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT/"data"
ADDED = DATA/"expansion-13"


def check(seeds):
    members = read_rows(ADDED/"members.csv")
    include = {a["rule"] for a in members}
    ids = {a["shape_id"] for a in members}
    assert len(ids)==72 and len(members)==len(include)==109
    assert len({r["traversal_id"] for r in members})==105
    source = {a["rule"]:a for a in cases(DATA/"thirteen/certificates.csv")}
    atlas = {r["rule"]:r for r in read_rows(DATA/"shape-members.csv")}
    proofs = {r["rule"]:r for r in json.loads((DATA/"proof-records.json").read_text())
              if r.get("edition")=="v1.25.0"}
    assert set(proofs)==include
    assert {a["rule"] for a in source.values() if a["shape_id"] in ids}==include
    assert {a["shape_id"] for a in source.values()}<={r["shape_id"] for r in atlas.values()}
    assert sum(source[w]["period"] for w in include)==117174
    drawn = {}
    witnesses = read_rows(ADDED/"witnesses.csv")
    assert len(witnesses)==169 and len({r["shape_id"] for r in witnesses})==34
    with zipfile.ZipFile(DATA/"thirteen/evidence.zip") as archive:
        for item in members:
            w = item["rule"]
            a = source[w]
            assert all(item[k]==a[k]==atlas[w][k] for k in ("shape_id","traversal_id"))
            assert int(item["period"])==a["period"]==int(atlas[w]["least_period"])
            assert a["trace_sha256"]==proofs[w]["trace_sha256"]
            assert a["certified_from"]==proofs[w]["certified_from"]
            for k in ("path","pose","full"):
                assert a[k]==int(atlas[w][k+"_onset"])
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
    assert len({r["traversal_id"] for r in members if r["same_order"]=="1"})==13
    samples = {}
    for name in {r["source"] for r in witnesses} - {"seeds.tsv"}:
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
        else:
            row = samples[a["source"]][int(a["line"])-2]
            assert (row["number"],row["word"])==(a["number"],a["word"])
            t = row["turns"]
        assert int(a["period"])==len(t)
        assert digest(shape_word(t))==a["traversal_id"]
        assert draw_id(edge_pattern(t))==a["shape_id"]
        assert common_strip_match(drawn[a["shape_id"]],t)
    matches = [a for a in cases(DATA/"fourteen/certificates.csv") if a["shape_id"] in ids]
    assert len(matches)==107 and len({a["shape_id"] for a in matches})==32
    assert sum(a["traversal_id"] in {r["traversal_id"] for r in members} for a in matches)==40
    with zipfile.ZipFile(DATA/"fourteen/evidence.zip") as archive:
        for a in matches:
            w = a["rule"]
            rows = csv.DictReader(archive.read(w+"/trace.csv").decode().splitlines())
            t = "".join(w[int(q["read"])] for q in rows)
            assert common_strip_match(drawn[a["shape_id"]],t)
            assert digest(shape_word(t))==a["traversal_id"]
            page = ROOT/"shapes"/(a["shape_id"][:20]+".html")
            assert "fourteen.html#"+w in page.read_text()


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seeds",type=Path,help="Compare saved cycles with McNamara's pinned seeds.tsv")
    check(parser.parse_args().seeds)
    print("72 drawings, 109 rules, 169 comparison records and 107 fourteen-letter matches checked.")
