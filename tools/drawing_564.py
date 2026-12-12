"""Display the two period-564 turn orders on a common lattice."""
import json
from pathlib import Path

from shape_geometry import MIRROR
from verify_shapes import read_rows

DATA = Path(__file__).resolve().parents[1] / "data"
DIR = DATA / "period-564"


def comparison():
    cert = json.loads((DIR / "certificate.json").read_text())
    exact, alternative = cert["examples"][:2]
    assert [exact["number"], alternative["number"]] == [1206673, 2494062]

    def cycle(path, word):
        return "".join(word[int(r["read"])] for r in read_rows(path))

    a = cycle(DATA / "traces/LRRRLRRL.csv", "LRRRLRRL")
    b = cycle(DIR / "2494062.csv", alternative["word"])
    if alternative["reflect"]:
        b = b.translate(MIRROR)
    j = alternative["phase"]
    b = b[j:] + b[:j]
    assert sum(x != y for x, y in zip(a, b)) == 74
    return f'''<section id="comparison" class="walk564">
<h2>Which way does the ant turn next?</h2>
<p>Two walks cover the same 80 edges. Count locations four cells west and four north of one another as the same place. The walks then agree on the count of every directed step and every two-step route at each location. <strong>Three steps</strong> reveal the difference.</p>
<div class="walk-controls" hidden>
<div class="walk-toolbar"><label for="walk-start">Starting phase <output id="walk-phase" for="walk-start">148</output></label>
<div><button type="button" data-start="0">Start</button><button type="button" data-start="148">First split</button><button type="button" data-start="172">Widest gap</button><button type="button" data-start="198">Reunion</button></div></div>
<input type="range" min="0" max="563" value="148" id="walk-start" step="1">
<div class="walk-views">
<figure><figcaption><strong>LRRRLRRL</strong><span></span></figcaption><svg viewBox="0 0 420 296" role="img"></svg></figure>
<figure><figcaption><strong>Rule 2,494,062</strong><span></span></figcaption><svg viewBox="0 0 420 296" role="img"></svg></figure>
</div>
<p id="walk-result" aria-live="polite"></p>
<p class="walk-key">Open circle marks the start. Solid dot marks the end. North is up. The grey lines show a whole period. The selected steps can run into the next copy.</p>
</div>
<p>At phase 148 both ants go south. One turns west and the other east, then both go north. Only the second walk makes that south–east–north sequence from this starting site or any of its translates by (−4, +4).</p>
<p>We aligned the incoming headings and starting points and tried every cyclic shift and reflection. Even the closest alignment differs at <strong>74 of 564 turns</strong>. Phase zero is the first full event of <a href="../index.html#LRRRLRRL">LRRRLRRL</a>. The comparison starts the second walk at phase 554 of <a href="../data/period-564/2494062.csv">its physical trace</a>.</p>
<h2>Earlier examples of both orders</h2>
<p>In the November 2026 volunteer map, 1,515 numbered rules belong to the two groups with period 564, diagonal displacement of four cells on each axis and absolute winding 36. We replayed all of them from blank. Of those, 797 draw this highway.</p>
<ul><li><strong>548</strong> follow the turn order of <code>LRRRLRRL</code>, including <a href="{exact['source']}">yolandalml’s rule 1,206,673</a> from 8 May 2020.</li>
<li><strong>249</strong> follow the second order, including <a href="{alternative['source']}">Wicmage’s rule 2,494,062</a> from 25 May 2020.</li></ul>
<p>These counts refer to that sample. Only the eight-letter word and <a href="../index.html#LRRRLRRLLRRRLRRL">its doubled spelling</a> have atlas cards here. Their paths agree throughout and their read states differ at 47 phases per cycle.</p>
<h2 id="halves">Why the period takes two spatial repeats</h2>
<p>The drawing repeats two cells west and two north. A 282-move walk takes 141 horizontal and 141 vertical steps, so both coordinates of its displacement are odd. It can never reach the required (−2, +2). From phase zero the two halves travel (−1, +3) and (−3, +1). Each visits all 80 edges when translated copies are identified.</p>
<p><a href="../data/period-564/volunteers.csv.gz">Numbered traces (CSV, gzip)</a> · <a href="../data/period-564/certificate.json">Certificate and sources</a> · <a href="https://github.com/lcww1/turmite-highway-atlas/blob/v1.9.0/METHODS.md#the-80-edge-drawing">Reproduce the comparison</a></p>
<script type="application/json" id="walk-cycles">{json.dumps([a, b])}</script><script src="../period-564.js"></script>
</section>'''
