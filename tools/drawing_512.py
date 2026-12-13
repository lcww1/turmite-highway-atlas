"""Find the edge classes that fail the half-displacement test."""
import json
from pathlib import Path

from verify_extensions import table

DATA = Path(__file__).resolve().parents[1]/"data"
WORD = "LRLRLRRLR"


def split():
    p = [(x,y) for _,x,y,_,_ in table(DATA/"traces"/(WORD+".csv"))]
    p.append((p[0][0]-2,p[0][1]-6))
    # A unit edge has a unique west or south endpoint. Under (-2,-6),
    # its x parity and 3x-y stay fixed. A half shift toggles parity.
    keys = {}
    for i,(v,w) in enumerate(zip(p,p[1:])):
        x,y = min(v,w)
        keys.setdefault((x%2,3*x-y,v[1]==w[1]),[]).append(i)
    missing = [steps for (k,d,h),steps in keys.items() if (1-k,d,h) not in keys]
    assert len(keys)==153 and len(missing)==11
    return p,missing


def panel():
    points,missing = split()
    buttons = "".join(f'<button type="button" aria-pressed="false">{i}</button>' for i in range(1,12))
    return f"""<section id="half-step">
<h2>Why this drawing needs all six rows</h2>
<p>Each period moves two cells west and six south. Would shifting by just one west and three south reproduce the same set of edges? Of the 153 distinct edges per repeat, 142 form 71 pairs under this shift. The remaining <strong>11 edges</strong> rule it out.</p>
<div id="half-view" hidden>
<svg viewBox="-166 380 21 22" role="img" aria-label="One physical period with an edge and its missing shifted counterpart"></svg>
<div><p><strong>Inspect an unmatched edge</strong></p>
<div class="sr-lengths" role="group" aria-label="Unmatched edge">{buttons}</div>
<p id="half-label" aria-live="polite"></p>
<p>The solid orange edge occurs in the walk. Its dashed blue counterpart is absent even when all translated copies of the period are included. North is up.</p></div>
</div>
<p>The spatial test ignores order and repeated visits. Separately, the direction sequence rules out every shorter time period. <a href="../data/period-512/certificate.json">Source checks and trace digests</a> · <a href="../data/traces/LRLRLRRLR.csv">512 departures</a></p>
<script type="application/json" id="half-data">{json.dumps([points,missing],separators=(",",":"))}</script>
<script src="../half-step.js"></script></section>"""
