"""Verify 619 fourteen-letter reports including the six pilot strata."""
from collections import defaultdict
import argparse
import json
from pathlib import Path
import tempfile
import zipfile

from build_shape_index import document
from replay_sheet import validate
from verify_extensions import ROOT
from verify_nine import cases

DATA = ROOT/"data/fourteen"


def check(tmp, blank, pilot, archive):
    entries = list(cases(DATA/"certificates.csv"))
    assert len(entries)==len({a["rule"] for a in entries})==619
    assert sum(a["period"] for a in entries)==253598
    assert len({a["shape_id"] for a in entries})==177
    assert len({a["traversal_id"] for a in entries})==492
    assert len({a["highway_id"] for a in entries})==484
    groups = defaultdict(list)
    for a in entries:
        x,y = sorted([abs(a["dx"]),abs(a["dy"])])
        kind = "axial" if x==0 else "diagonal" if x==y else "oblique"
        label = kind+("-literal" if a["rule"]==a["numbered_word"] else "-mirror")
        assert label==a["stratum"]
        groups[label].append(a)
    assert [len(groups[k]) for k in sorted(groups)]==[8,13,255,304,18,21]
    summary = []
    for label, group in sorted(groups.items()):
        ranks = {i*(len(group)-1)//5 for i in range(6)}
        for j,r in enumerate(group):
            assert r["group"]==("pilot" if j in ranks else "follow-up")
        selected = [group[i] for i in sorted(ranks)]
        periods = ", ".join(str(a["period"]) for a in selected)
        summary.append(f'<tr><td>{label.replace("-"," · ")}</td><td>{len(group)}</td>'
                       f'<td>{periods}</td><td>{sum(a["period"] for a in selected):,}</td></tr>')
    sample = [a for a in entries if a["group"]=="pilot"]
    assert len(sample)==36 and sum(a["period"] for a in sample)==61314
    assert len({r["shape_id"] for r in sample})==30
    assert len({r["traversal_id"] for r in sample})==35
    late = [a for a in entries if a["full"]-a["path"]>=a["period"]]
    assert len(late)==7 and all(r["group"]=="follow-up" for r in late)
    longest = max(entries,key=lambda a:a["path"])
    assert (longest["rule"],longest["path"])==("LRLRRLRLRLRLLL",101506508)
    assert (entries[-1]["rule"],entries[-1]["period"])==("LLLLLRRRRRRRLL",28224)
    z, = [a for a in late if a["full"]-a["path"]>=2*a["period"]]
    assert (z["rule"],z["period"],z["path"],z["full"])==("LLRRRLLLLLRLLL",484,185965,187048)
    items,rows = validate(entries,14,"fourteen",tmp,blank,pilot,archive,(2232,1069,13082))
    return page(items,rows,summary)


def page(items,rows,summary):
    body = f"""<p class="breadcrumb"><a href="coverage.html">Rule coverage</a> · Length 14</p>
<h1>619 highways from blank</h1>
<p>These 619 reports yield <strong>177 drawings</strong> and <strong>492 ordered traversals</strong>. Every report through fourteen letters in the inventory now has a propagation proof. Across the 16,383 rules in that range, 2,232 have proved highways, 1,069 have exclusions and 13,082 remain unresolved.</p>
<p><a href="#pilot">See the 36-case pilot</a> · <a href="#delay">Why the readings can lag two periods</a> · <a href="thirteen.html">Length 13</a></p>
<section id="walk13" hidden><h2><a id="word13" href="coverage.html"></a></h2>
<p id="details13"></p><canvas id="map13" role="img" aria-label="One full period, north up"></canvas>
<p>North is up. The open circle marks the start of the full event cycle. The orange dot marks its end. <a id="shape13" hidden>See this drawing in the catalogue</a></p>
<p id="siblings13"></p></section>
<h2>Onsets in completed moves</h2>
<p>Select a rule to see its path. The three columns mark the first permanent repetition of position, position with incoming heading, and both with the colour read. The delay is full onset minus path onset.</p>
<div id="filters13" hidden><label>Rule or period <input id="query13" type="search" size="15"></label>
<label>Show <select id="scope13"><option value="all">All reports</option><option value="pilot">Pilot (36)</option><option value="follow">Follow-up (583)</option><option value="lag">Delay ≥ period (7)</option><option value="same">Same drawing as selection</option></select></label>
<label>Drift <select id="direction"><option value="">All</option><option value="axial">Axial</option><option value="diagonal">Diagonal</option><option value="oblique">Oblique</option></select></label>
<label>Spelling <select id="orientation"><option value="">Both</option><option value="literal">Literal</option><option value="mirror">Mirror</option></select></label> <output id="count13"></output></div>
<div class="sr-scroll" id="table13" tabindex="0" role="region" aria-label="Fourteen-letter certificates"><table><thead><tr>
<th>Rule</th><th>Period</th><th>Drift</th><th>Path</th><th>Heading too</th><th>Full event</th><th>Delay</th><th>Volunteer</th><th>Highway ID</th><th>Batch</th></tr></thead>
<tbody>{''.join(rows)}</tbody></table></div>
<h2 id="delay">Two full periods and another 115 moves</h2>
<p>For <a href="#LLRRRLLLLLRLLL">LLRRRLLLLLRLLL</a> the path repeats at move 185,965. The readings settle at 187,048. That delay of 1,083 moves exceeds twice its 484-move period. All seven delays of at least one period occurred in the follow-up.</p>
<p>The longest period belongs to <a href="#LLLLLRRRRRRRLL">LLLLLRRRRRRRLL</a> at 28,224 moves. The latest path onset belongs to <a href="#LRLRRLRLRLRLLL">LRLRRLRLRLRLLL</a> at 101,506,508 moves on a 158-move period.</p>
<h2 id="pilot">Six groups of six</h2>
<p>We split the reports by drift and whether the numbered rule is the L-first word or its whole-word mirror. Within each group we tested six ranks spanning the shortest to longest period. The 36 pilot walks yielded 61,314 departures, 30 drawings and 35 orders.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Pilot by stratum"><table><thead><tr><th>Group</th><th>Reports</th><th>Six sampled periods</th><th>Departures</th></tr></thead><tbody>{''.join(summary)}</tbody></table></div>
<p>All 36 passed, then all 583 follow-ups passed the same numbered, literal and independent forward checks. Langton’s Ant Project volunteers had already reported the highways. Counts of distinct drawings and orders describe this sheet alone.</p>
<p><a href="data/fourteen/certificates.csv">Certificates and timings</a> · <a href="data/fourteen/evidence.zip">All traces, onset windows and numbered turns (ZIP)</a> · <a href="data/coverage/evidence/assignments.csv">Volunteer assignments</a> · <a href="data/coverage/evidence/descriptors.csv">Highway descriptors</a> · <a href="tools/verify_fourteen.py">Checker</a></p>
<script id="paths13" type="application/json">{json.dumps(items,separators=(',',':'))}</script><script src="data/shape-map.js"></script><script src="thirteen.js"></script>"""
    return document("Fourteen-letter reports",'<a href="coverage.html">Coverage</a><a href="shapes.html">Shapes</a>',body)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blank",action="store_true",help="Run three fresh walks for each report")
    parser.add_argument("--pilot",action="store_true",help="Restrict fresh runs to the original 36")
    parser.add_argument("--write",action="store_true",help="Regenerate fourteen.html")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp, zipfile.ZipFile(DATA/"evidence.zip") as archive:
        content = check(Path(temp),args.blank or args.pilot,args.pilot,archive)
    if args.write:
        (ROOT/"fourteen.html").write_text(content)
    assert (ROOT/"fourteen.html").read_text()==content
    print("619 certificates, 253,598 departures, 177 drawings and 492 traversals checked.")
