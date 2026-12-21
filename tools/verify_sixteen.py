"""Verify 2219 sixteen-letter reports including the six pilot strata."""
from collections import defaultdict
import argparse
import json
from pathlib import Path
import tempfile
import zipfile

from build_shape_index import document
from replay_sheet import validate
from long_walks import profiles
from verify_extensions import ROOT
from verify_nine import cases

DATA = ROOT/"data/sixteen"


def check(tmp, blank, pilot, archive):
    entries = list(cases(DATA/"certificates.csv"))
    assert len(entries)==len({a["rule"] for a in entries})==2219
    assert sum(a["period"] for a in entries)==2688982
    assert len({a["shape_id"] for a in entries})==434
    assert len({a["traversal_id"] for a in entries})==1472
    assert len({a["highway_id"] for a in entries})==1355
    groups = defaultdict(list)
    for a in entries:
        x,y = sorted([abs(a["dx"]),abs(a["dy"])])
        kind = "axial" if x==0 else "diagonal" if x==y else "oblique"
        label = kind+("-literal" if a["rule"]==a["numbered_word"] else "-mirror")
        assert label==a["stratum"]
        groups[label].append(a)
    assert [len(groups[k]) for k in sorted(groups)]==[34,42,907,1096,69,71]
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
    assert len(sample)==36 and sum(a["period"] for a in sample)==1862564
    assert len({r["shape_id"] for r in sample})==33
    assert len({r["traversal_id"] for r in sample})==35
    late = [a for a in entries if a["full"]-a["path"]>=a["period"]]
    assert len(late)==54 and all(r["group"]=="follow-up" for r in late)
    longest = max(entries,key=lambda a:a["path"])
    assert (longest["rule"],longest["path"])==("LLRLLLRRRLLLRLLR",98091602)
    assert (entries[-1]["rule"],entries[-1]["period"])==("LLRLRRLRRRLLLLLL",1769928)
    z = max(late,key=lambda r:(r["full"]-r["path"])/r["period"])
    assert (z["rule"],z["period"],z["path"],z["full"])==("LLRRLLRRRLLLRLLR",270,7052405,7054423)
    items,rows = validate(entries,16,"sixteen",tmp,blank,pilot,archive,(9316,3784,52435))
    return page(items,rows,summary)


def page(items,rows,summary):
    body = f"""<p class="breadcrumb"><a href="coverage.html">Rule coverage</a> · Length 16</p>
<h1>2,219 highways from blank</h1>
<p>These reports yield <strong>434 drawings</strong> and <strong>1,472 ordered traversals</strong>. Every highway report through length sixteen in the reviewed inventory has a propagation proof. This study preceded the <a href="frontier.html">838 frontier highways</a>. The <a href="coverage.html">current ledger</a> covers all 65,535 L-first words.</p>
<p><a href="#pilot">The 36-case pilot</a> · <a href="#giant">A 1,769,928-move period</a> · <a href="#delay">A seven-period delay</a> · <a href="fifteen.html">Length 15</a></p>
<section id="walk13" data-initial="LLRLRRLRRRLLLLLL" hidden><h2><a id="word13" href="coverage.html"></a></h2>
<p id="details13"></p><canvas id="map13" role="img" aria-label="One full period, north up"></canvas>
<a id="large-link" hidden><img id="large-image" alt="Physical period, north up" style="display:block;width:100%;height:clamp(320px,58vh,650px);object-fit:contain">Open the full-resolution edge map</a>
<p>North is up. The open circle marks the start of the full event cycle. The orange dot marks its end. <a id="shape13" hidden>See this drawing in the catalogue</a></p>
<div id="gap-profile" hidden><h3>Crossings across the strip</h3>
<p>Each step crosses a gap between two neighbouring diagonals parallel to the drift. Drag the slider to inspect one gap. The bars count crossings in both directions over one full period.</p>
<svg width="100%" height="124" preserveAspectRatio="none" viewBox="0 0 1000 124" aria-label="Crossings per diagonal gap" role="img"><path fill="#27676d"></path><rect width="5" height="124" fill="#da6128"></rect></svg>
<input type="range" style="width:100%;accent-color:#17575e" aria-label="Diagonal gap" min="1">
<output style="display:block"></output><a href="data/sixteen/crossings.csv">Download crossing counts</a></div>
<script type="application/json" id="gap-data">{json.dumps(profiles("sixteen"),separators=(',',':'))}</script>
<p id="siblings13"></p></section>
<h2>Onsets in completed moves</h2>
<p>Select a rule to see its path. The three columns mark the first permanent repetition of position, position with incoming heading, and both with the colour read. The delay is full onset minus path onset.</p>
<div id="filters13" hidden><label>Rule or period <input id="query13" type="search" size="15"></label>
<label>Show <select id="scope13"><option value="all">All reports</option><option value="pilot">Pilot (36)</option><option value="follow">Follow-up (2,183)</option><option value="lag">Delay ≥ period (54)</option><option value="same">Same drawing as selection</option></select></label>
<label>Drift <select id="direction"><option value="">All</option><option value="axial">Axial</option><option value="diagonal">Diagonal</option><option value="oblique">Oblique</option></select></label>
<label>Spelling <select id="orientation"><option value="">Both</option><option value="literal">Literal</option><option value="mirror">Mirror</option></select></label> <output id="count13"></output></div>
<div class="sr-scroll" id="table13" tabindex="0" role="region" aria-label="Sixteen-letter certificates"><table><thead><tr>
<th>Rule</th><th>Period</th><th>Drift</th><th>Path</th><th>Heading too</th><th>Full event</th><th>Delay</th><th>Volunteer</th><th>Highway ID</th><th>Batch</th></tr></thead>
<tbody>{''.join(rows)}</tbody></table></div>
<h2 id="giant">24 repeats in one period</h2>
<p><a href="#LLRLRRLRRRLLLLLL">LLRLRRLRRRLLLLLL</a> travels 336 cells west and 336 north in 1,769,928 moves. Its path begins repeating after 65,141,344 moves, the heading joins one move later and the reading settles at 65,141,349. The witness at 67,257,264 moves proves propagation. The compact record gives the initial pose and every colour read.</p>
<p>Compare the <a href="fifteen.html#LLRLRRLRRRLLLLL">fifteen-letter relative</a>. Both drawings repeat after a shift of 14 cells on each axis. Their edges differ. The shorter word uses 20,189 edges per repeat and advances 312 repeats per period. This word uses 13,749 edges per repeat and advances 24.</p>
<h2 id="delay">Seven periods and another 128 moves</h2>
<p>For <a href="#LLRRLLRRRLLLRLLR">LLRRLLRRRLLLRLLR</a> the path repeats at move 7,052,405. The readings settle at 7,054,423, a delay of 2,018 moves on a 270-move period. All 54 delays of a period or more occurred outside the pilot. The latest path onset on this sheet belongs to <a href="#LLRLLLRRRLLLRLLR">LLRLLLRRRLLLRLLR</a> at 98,091,602 moves.</p>
<h2 id="pilot">Six groups of six</h2>
<p>We split the reports by drift and whether the numbered rule is the L-first word or its whole-word mirror. Within each group we tested six ranks spanning the shortest to longest period. The 36 pilot walks yielded 1,862,564 departures, 33 drawings and 35 orders.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Pilot by stratum"><table><thead><tr><th>Group</th><th>Reports</th><th>Six sampled periods</th><th>Departures</th></tr></thead><tbody>{''.join(summary)}</tbody></table></div>
<p>All 36 passed, then all 2,183 follow-ups passed the same numbered, literal and independent forward checks. Langton’s Ant Project volunteers had already reported the highways. Counts of distinct drawings and orders describe this sheet alone.</p>
<p><a href="data/sixteen/certificates.csv">Certificates and timings</a> · <a href="data/sixteen/evidence.zip">Traces, windows and compact read streams (ZIP)</a> · <a href="data/coverage/evidence/assignments.csv">Volunteer assignments</a> · <a href="data/coverage/evidence/descriptors.csv">Highway descriptors</a> · <a href="tools/verify_sixteen.py">Checker</a></p>
<script id="paths13" type="application/json">{json.dumps(items,separators=(',',':'))}</script><script src="data/shape-map.js"></script><script src="thirteen.js"></script>"""
    return document("Sixteen-letter reports","Studies",body)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blank",action="store_true",help="Run three fresh walks for each report")
    parser.add_argument("--pilot",action="store_true",help="Restrict fresh runs to the original 36")
    parser.add_argument("--write",action="store_true",help="Regenerate sixteen.html")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp, zipfile.ZipFile(DATA/"evidence.zip") as archive:
        content = check(Path(temp),args.blank or args.pilot,args.pilot,archive)
    if args.write:
        (ROOT/"sixteen.html").write_text(content)
    assert (ROOT/"sixteen.html").read_text()==content
    print("2,219 certificates, 2,688,982 departures, 434 drawings and 1,472 traversals checked.")
