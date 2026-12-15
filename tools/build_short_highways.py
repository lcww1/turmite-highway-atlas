"""Build the Field Atlas cross-index and verify its correspondence to the short cards."""
import argparse
from collections import defaultdict
from pathlib import Path

from build_coverage import primitive
from verify_sweep import BASE, check_period, replication
from build_shape_index import document
from verify_shapes import read_rows

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
FIELD = "https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/"


def build(checkout):
    table = DATA / "coverage/evidence/field-highways.csv"
    ledger = read_rows(table)
    line = {r["rule"]: i for i, r in enumerate(ledger, 2)}
    atlas = {r["rule"]: r for r in read_rows(DATA / "highways.csv") if len(r["rule"]) <= 8}
    shapes = {r["rule"]: r for r in read_rows(DATA / "shape-members.csv")}
    assert len(atlas) == 53
    assert len(line) == len(ledger) == 45
    later = {"LLRRRLRR", "LRRLRRRL"}
    assert set(line) | later == {w for w in atlas if primitive(w) == w}
    assert {primitive(w) for w in atlas} == set(line) | later
    expected = defaultdict(list)
    if checkout:
        folder = checkout / "data/short-sweep"
        assert (folder / "highways.csv").read_bytes() == table.read_bytes()
        for event in read_rows(folder / "periods.csv"):
            expected[event.pop("rule")].append(event)
        assert set(expected) == set(line)

    total = 0
    cards, rows = [], []
    for r in sorted(ledger, key=lambda a: -int(a["path"])):
        w = r["rule"]
        record = atlas[w]
        trace = read_rows(DATA / "traces" / (record["trace_rule"] + ".csv"))
        assert len(trace) == int(r["period"])
        if checkout:
            assert trace == expected[w]
        total += len(trace)
        assert [record[k] for k in ("least_period", "dx", "dy", "path_onset", "pose_onset", "full_onset")] == [
            r[k] for k in ("period", "dx", "dy", "path", "pose", "full")]
        shape = "shapes/" + shapes[w]["shape_id"][:20] + ".html"
        source = FIELD + "highways.csv#L" + str(line[w])
        period, path, pose, full = (int(r[k]) for k in ("period", "path", "pose", "full"))
        drift = f'({int(r["dx"]):+d}, {int(r["dy"]):+d})'
        cards.append(f'''<article data-rule="{w}" data-period="{period}" data-path="{path}">
<a href="index.html#{w}"><img alt="Highway of {w}" width="1000" height="470" src="{record['image']}"></a>
<h2><a href="index.html#{w}">{w}</a></h2>
<p>Period <strong>{period:,}</strong> · drift {drift}</p>
<p>Path onset <strong>{path:,}</strong><br>Full event {full:,}</p>
<p><a href="{shape}">Drawing</a> · <a href="{source}">Field Atlas proof</a></p></article>''')
        rows.append(f'| [{w}](../{record["page"]}) | {period:,} | {drift} | {path:,} | {pose:,} | {full:,} | [Proof]({source}) |')
    assert total == 11406
    assert len({shapes[w]["shape_id"] for w in line}) == 22
    assert len({shapes[w]["traversal_id"] for w in line}) == 39
    added = [a for a in read_rows(DATA / "sweep/certificates.csv") if len(a["rule"]) <= 8]
    assert len(added) == 5 and not set(line).intersection(a["rule"] for a in added)
    all_records = [shapes[w] for w in line] + added
    assert len({a["shape_id"] for a in all_records}) == 26
    assert len({a["traversal_id"] for a in all_records}) == 44
    for a in sorted(added, key=lambda r: int(r["path"])):
        w = a["rule"]
        total += len(check_period(a)) - 1
        period, path, pose, full = (int(a[k]) for k in ("period", "path", "pose", "full"))
        drift = f'({int(a["dx"]):+d}, {int(a["dy"]):+d})'
        source = (replication.BASE if w==replication.EXIT else BASE) + a["source"]
        plate = ""
        if w in later:
            assert read_rows(DATA/"traces"/(w+".csv")) == read_rows(DATA/"sweep"/(w+".csv"))
            plate = f'<a href="index.html#{w}">Twelve periods</a> · '
        cards.insert(0, f"""<article data-rule="{w}" data-period="{period}" data-path="{path}">
<a href="sweep.html#{w}"><img alt="Highway of {w}" width="1000" height="470" src="data/sweep/{w}.svg"></a>
<h2><a href="sweep.html#{w}">{w}</a></h2>
<p>Period <strong>{period:,}</strong> · drift {drift}</p>
<p>Path onset <strong>{path:,}</strong><br>Full event {full:,}</p>
<p>{plate}<a href="data/sweep/{w}.csv">Physical trace</a> · <a href="{source}">Field Atlas proof</a></p></article>""")
        rows.insert(0, f'| [{w}](https://lcww1.github.io/turmite-highway-atlas/sweep.html#{w}) | {period:,} | {drift} | {path:,} | {pose:,} | {full:,} | [Proof]({source}) |')
    assert total == 15690
    repeat = sorted(set(atlas) - set(line) - later, key=lambda w: (len(w), w))
    extras = " · ".join(f'<a href="index.html#{w}">{w}</a>' for w in repeat)
    options = "".join(f'<option value="{i}">{i} letters</option>' for i in range(2, 9))
    intro = ("All 50 primitive highway proofs in the Field Atlas short sweep have illustrated records here. "
             "Together they cover 26 drawings in 44 turn orders. A primitive word cannot be written as "
             "repetitions of a shorter word. This collection covers the known proofs. Other blank starts remain unresolved.")
    body = f'''<h1>Short highways</h1><p>{intro}</p>
<p><a href="https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/">Field Atlas sweep</a> · <a href="data/coverage/evidence/field-highways.csv">Original 45 records</a> · <a href="sweep.html">Five later short highways and three longer ones</a> · <a href="coverage.html">Check all rules</a></p>
<div id="short-tools" hidden><label>Word length<select id="short-length"><option value="0">All lengths</option>{options}</select></label>
<label>Order by<select id="short-sort"><option value="path">Latest path onset</option><option value="period">Longest period</option><option value="word">Length and spelling</option></select></label>
<p id="short-total" role="status"></p></div>
<div id="short-grid" class="drawing-grid">{"".join(cards)}</div>
<h2>Six repeated spellings</h2><p>The atlas also illustrates six repeated words through length eight. Their paths agree with those of their shorter roots. Each has its own rule card.</p>
<div class="member-list">{extras}</div><script src="short-proof-index.js"></script>'''
    html = document("Short highways", "Studies", body)
    md = ["# Short highways", "", intro, "", "[Browse all plates](https://lcww1.github.io/turmite-highway-atlas/short-proof-index.html) · [Coverage](https://lcww1.github.io/turmite-highway-atlas/coverage.html)", "",
          "| Rule | Period | Drift (E, N) | Path onset | Pose onset | Full event | Field Atlas |",
          "|---|---:|---|---:|---:|---:|---|", *rows, "", "## Six repeated spellings", "",
          " · ".join(f'[{w}](../{atlas[w]["page"]})' for w in repeat), ""]
    return {ROOT / "short-proof-index.html": html, ROOT / "catalogue/short-proof-index.md": "\n".join(md)}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--field", type=Path, help="Field Atlas checkout at commit 418d722")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for file, source in build(args.field).items():
        if args.check:
            assert file.read_text() == source, file
        else:
            file.write_text(source)
    print("50 primitive rules, 15,690 departures, 44 orders, 26 drawings and six repeated spellings checked.")
