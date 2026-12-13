"""Compare ordered motion, edge multiplicities and the diagonal strip separately."""
from collections import Counter
import json
from pathlib import Path

from verify import records

DATA = Path(__file__).resolve().parents[1]/"data"
DIR = DATA/"period-484"


def paths():
    # Rotate/reflect both measured drifts to (+2,+2). Exchange axes on the
    # numbered example to put corresponding sides of the strip together.
    for source, phase, transform in [
        (DATA/"traces/LLLLRLRRL.csv", 183, lambda x,y: (x,-y)),
        (DIR/"210657071/trace.csv", 221, lambda x,y: (-y,x)),
        (DATA/"traces/LLLRRRLLL.csv", 0, lambda x,y: (-x,-y)),
    ]:
        p = [transform(int(r["x"]),int(r["y"])) for r in records(source)]
        u,v = p[phase]
        yield [(x-u,y-v) for x,y in p[phase:]]+[(x+2-u,y+2-v) for x,y in p[:phase+1]]


def edges(path):
    low = min(y-x for x,y in path)
    return [(y-x-low, u-x, v-y) for (x,y),(u,v) in zip(path,path[1:])]


def bands(path):
    counts = Counter((min(y-x,v-u),y==v) for (x,y),(u,v) in zip(path,path[1:]))
    low = min(k for k,h in counts)
    assert len(counts)==36
    values = []
    for k in range(low,low+18):
        assert counts[k,True] == counts[k,False] > 0
        values.append(counts[k,True])
    return values


def panel():
    a,b,c = paths()
    ab = bands(a)
    assert bands(b)==ab and Counter(edges(a))==Counter(edges(b))
    rows = "".join(f"<tr><td>{k}</td><td>{x}</td><td>{x}</td><td>{y}</td></tr>"
                   for k,(x,y) in enumerate(zip(ab,bands(c)),1))
    return f"""<section id="comparison">
<h2>The same 484 moves in a different order</h2>
<p>Two walks cover these 36 edges in 484 moves. Even the number of times they take each directed edge agrees after alignment. Start at phase 183 of <a href="../index.html#LLLLRLRRL">LLLLRLRRL</a> and phase 221 of <a href="https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=210657071&amp;fields=1023">volunteer 210,657,071</a>. Their next <strong>242 moves</strong> agree. That is half a period and the longest match over all phase pairs.</p>
<div class="walk-pair" hidden>
<div class="walk-panels">
<div><strong>LLLLRLRRL</strong><svg viewBox="-5 -4 15 16" role="img" aria-label="Aligned nine-letter path"></svg><output></output></div>
<div><strong>Volunteer 210,657,071</strong><svg viewBox="-5 -4 15 16" role="img" aria-label="Aligned volunteer path"></svg><output></output></div>
</div>
<div class="walk-controls"><button type="button" data-step="-1" aria-label="Previous move">−1</button><input type="range" min="0" max="484" value="243" aria-label="Completed moves from aligned starts"><button type="button" data-step="1" aria-label="Next move">+1</button></div>
<p class="walk-status" aria-live="polite"></p>
<div class="walk-jumps"><button type="button" data-time="242">Last shared move</button><button type="button" data-time="243">First split</button><button type="button" data-time="257">Meet again</button><button type="button" data-time="484">End of period</button></div>
<p>The pale line shows the full route. The dark line follows the last 12 moves. Orange marks the current head. Both displays start at (0, 0) and end at (2, 2) in comparison coordinates.</p>
</div>
<p>After move 242 both heads are at (1, 1). On move 243 the nine-letter walk goes down and the volunteer walk goes up. They next occupy the same position after move 257. The original traces keep their measured coordinates and incoming headings.</p>
<h2>Why the 488-move walk takes four extra moves</h2>
<p><a href="../index.html#LLLRRRLLL">LLLRRRLLL</a> takes 488 moves on this drawing. Under the alignment below it adds 72 crossings on some edges and removes 68 on others. In all, <strong>28 of 36</strong> counts change. The net difference of four hides a much larger change in how the strip is used.</p>
<details><summary>Compare all 36 edge counts</summary>
<p>With each drift aligned to (+2, +2), the drawing spans 18 gaps between adjacent diagonals of constant <i>y − x</i>. Each gap contains one horizontal and one vertical edge up to translation by (1, 1). The two counts within each gap agree. Each table entry gives crossings of <em>each</em> edge in a full period.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Crossing counts per edge"><table><thead><tr><th>Gap</th><th>484 · nine letters</th><th>484 · volunteer</th><th>488 · nine letters</th></tr></thead><tbody>{rows}</tbody></table></div></details>
<p>MrCamoga reported the 488-move example in <a href="https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=455&amp;fields=1023">April 2019</a> and the long 484-move example in August 2023. Tim McNamara reported the nine-letter 484-move rule. The atlas first archived that order in <a href="../nine.html#LLLLRLRRL">v1.13.0</a>. The longer volunteer spelling is a comparison outside the survey.</p>
<p><a href="../data/period-484/210657071/trace.csv">Volunteer trace</a> · <a href="../data/period-484/comparison.json">Sources and witnesses</a> · <a href="https://github.com/lcww1/turmite-highway-atlas/blob/v1.14.0/METHODS.md#the-36-edge-drawing">Alignment and proof</a></p>
<script type="application/json" id="walk-data">{json.dumps([a,b],separators=(",",":"))}</script><script src="../walk-pair.js"></script></section>"""
