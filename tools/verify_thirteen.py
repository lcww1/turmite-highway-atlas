"""Check the 303 length-thirteen replays, sampled pilot and published viewer."""
import argparse
import json
from pathlib import Path
import tempfile
import zipfile

from build_shape_index import document
from replay_sheet import validate
from verify_extensions import ROOT
from verify_nine import cases

DATA = ROOT/"data/thirteen"


def check(tmp, blank, pilot, archive):
    entries = list(cases(DATA/"certificates.csv"))
    assert len({a["rule"] for a in entries})==len(entries)==303
    assert entries==sorted(entries,key=lambda a:(a["period"],int(a["number"])))
    assert sum(a["period"] for a in entries)==148626
    assert len({a["shape_id"] for a in entries})==98
    assert len({a["traversal_id"] for a in entries})==257
    axial = [a for a in entries if not a["dx"]*a["dy"]]
    oblique = [a for a in entries if a["dx"]*a["dy"] and abs(a["dx"])!=abs(a["dy"])]
    stress = entries[:2]+axial[-2:]+[oblique[-1],entries[-1]]
    pool = [a for a in entries if a not in stress]
    assert len(pool)==297
    systematic = [pool[(2*j+1)*len(pool)//36] for j in range(18)]
    assert sum(a["period"] for a in stress+systematic)==76102
    for a in entries:
        assert a["group"]==("stress" if a in stress else "systematic" if a in systematic else "follow-up")
    items,rows = validate(entries,13,"thirteen",tmp,blank,pilot,archive,(1154,542,6495))
    return page(items, rows)


def page(items, rows):
    body = f"""<p class="breadcrumb"><a href="coverage.html">Rule coverage</a> · Length 13</p>
<h1>303 highways from blank</h1>
<p>These were the last thirteen-letter reports awaiting proof. The ant traces <strong>98 drawings</strong> in <strong>257 distinct orders</strong>. Through length thirteen, 1,154 rules now have proved highways, 542 have exclusions and 6,495 remain unresolved.</p>
<section id="walk13" hidden><h2><a id="word13" href="coverage.html"></a></h2>
<p id="details13"></p><canvas id="map13" role="img" aria-label="One full period, north up"></canvas>
<p>North is up. The open circle marks the start of the full event cycle. The orange dot marks its end. <a id="shape13" hidden>See this drawing in the catalogue</a></p>
<p id="siblings13"></p></section>
<h2>Onsets in completed moves</h2>
<p>Select a rule to see its path. The three columns mark the first permanent repetition of position, position with incoming heading, and both with the colour read. The delay is full onset minus path onset.</p>
<div id="filters13" hidden><label>Rule or period <input id="query13" type="search" size="15"></label>
<label>Show <select id="scope13"><option value="all">All reports</option><option value="pilot">Pilot (24)</option><option value="follow">Follow-up (279)</option><option value="lag">Delay ≥ period (5)</option><option value="same">Same drawing as selection</option></select></label> <output id="count13"></output></div>
<div class="sr-scroll" id="table13" tabindex="0" role="region" aria-label="Thirteen-letter certificates"><table><thead><tr>
<th>Rule</th><th>Period</th><th>Drift</th><th>Path</th><th>Heading too</th><th>Full event</th><th>Delay</th><th>Volunteer</th><th>Highway ID</th><th>Batch</th></tr></thead>
<tbody>{''.join(rows)}</tbody></table></div>
<h2>What the pilot caught</h2>
<p>For <a href="#LLLLLRRLLRRRL">LLLLLRRLLRRRL</a> the path repeats from move 6,667. The colour readings settle at 6,881, a delay of 214 moves on a 110-move period. Five cases across the sheet need at least a full period. The largest period, <a href="#LLRLRRRLRRLLL">63,500</a>, has a delay of 2,885 moves.</p>
<p>We tested 18 evenly spaced ranks and six extreme cases first. All 24 passed, then all 279 remaining cases passed. Each result includes a numbered replay, a literal propagation check and an independent forward walk. The 148,626 departures are available below. The volunteer reports already identify the highways. Distinct drawings here count within this sheet and imply no priority claim.</p>
<p><a href="data/thirteen/certificates.csv">Certificates and timings</a> · <a href="data/thirteen/evidence.zip">All traces, onset windows and numbered turns (ZIP)</a> · <a href="data/coverage/evidence/assignments.csv">Volunteer assignments</a> · <a href="data/coverage/evidence/descriptors.csv">Highway descriptors</a> · <a href="tools/verify_thirteen.py">Checker</a></p>
<script id="paths13" type="application/json">{json.dumps(items,separators=(',',':'))}</script><script src="data/shape-map.js"></script><script src="thirteen.js"></script>"""
    return document("Thirteen-letter reports",'<a href="coverage.html">Coverage</a><a href="shapes.html">Shapes</a>',body)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blank",action="store_true",help="Run three fresh walks for each report")
    parser.add_argument("--pilot",action="store_true",help="Restrict fresh runs to the original 24")
    parser.add_argument("--write",action="store_true",help="Regenerate thirteen.html")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp, zipfile.ZipFile(DATA/"evidence.zip") as archive:
        content = check(Path(temp),args.blank or args.pilot,args.pilot,archive)
    if args.write:
        (ROOT/"thirteen.html").write_text(content)
    assert (ROOT/"thirteen.html").read_text()==content
    print("303 certificates, 148,626 departures, 98 drawings and 257 traversals checked.")
