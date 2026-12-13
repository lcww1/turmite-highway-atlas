"""Compare the 36-edge paths over six diagonal repeats."""
import json
from drawing_484 import DATA, bands, paths
from verify_extensions import table

WORD = "LLLLLRLRRL"


def comparison():
    # Align (-6,+6) to (+6,+6). Reuse the published axes for the shorter paths.
    p = [(-x,y) for _,x,y,_,_ in table(DATA/"traces"/(WORD+".csv"))]
    p.append((p[0][0]+6,p[0][1]+6))
    a,_,b = paths()
    return [[3*v for v in bands(a)],[3*v for v in bands(b)],bands(p)]


def panel():
    counts = comparison()
    rows = "".join(f'<tr><td>{i}</td><td>{a}</td><td>{b}</td><td>{c}</td></tr>'
                   for i,(a,b,c) in enumerate(zip(*counts),1))
    return f"""<section id="equal-distance">
<h2>How far does one period go?</h2>
<p>Add one L at the start of <a href="../index.html#LLLLRLRRL">LLLLRLRRL</a>. The new word <a href="../index.html#LLLLLRLRRL">LLLLLRLRRL</a> takes 1,772 moves per period and travels six cells along each axis. The shorter word travels two. The drawing remains the same.</p>
<a class="shape-plate" href="../index.html#LLLLLRLRRL"><img src="../images/LLLLLRLRRL.png" width="1000" height="470" alt="Twelve periods and one enlarged period for LLLLLRLRRL"></a>
<h2>Compare six diagonal repeats</h2>
<p>Over the same distance, three 484-move periods take <strong>1,452 moves</strong> and three 488-move periods take <strong>1,464</strong>. The ten-letter walk takes <strong>1,772</strong>. Where does it spend the extra moves?</p>
<div id="stride" hidden>
<div class="sr-lengths" role="group" aria-label="Compare the 1,772-move walk with"><b>Compare with</b><button type="button" aria-pressed="true">3 × 484</button><button type="button" aria-pressed="false">3 × 488</button></div>
<p id="stride-total" aria-live="polite"></p>
<p>Each pair of bars represents a gap. Teal shows the shorter period repeated three times. Orange shows one 1,772-move period.</p>
<div id="stride-bars" aria-hidden="true"></div>
<input type="range" min="1" max="18" value="6" aria-label="Gap between neighbouring diagonals">
<p id="stride-gap" aria-live="polite"></p>
</div>
<p>After aligning the arrows of travel, group the 36 edges into 18 gaps between adjacent diagonals. Each gap contains a horizontal and a vertical edge up to translation. Both have the same crossing count in each walk. In gap 6, for example, the ten-letter ant crosses each edge 98 times, compared with 54 for three 484-move periods.</p>
<details><summary>Crossings of each edge over six diagonal repeats</summary>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Six-repeat counts"><table><thead><tr><th>Gap</th><th>3 × 484</th><th>3 × 488</th><th>1 × 1,772</th></tr></thead><tbody>{rows}</tbody></table></div></details>
<h2>Same period, different drawing</h2>
<p><a href="https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=363340096&amp;fields=1023">Volunteer 363,340,096</a> also has period 1,772, absolute drift (6, 6) and winding −221. Its <a href="../data/period-1772/363340096/trace.csv">replayed path</a> has just <a href="a4f247deee76e60d0f99.html">24 edges per spatial repeat</a>. The longer spelling is a comparison outside the main survey.</p>
<a class="shape-plate" href="../data/period-1772/363340096/plate.png"><img src="../data/period-1772/363340096/plate.png" width="1000" height="470" alt="The 24-edge drawing for volunteer 363,340,096"></a>
<p><a href="../data/period-1772/review.json">Source checks</a> · <a href="../ten.html#LLLLLRLRRL">Ten-letter proof</a> · <a href="https://github.com/lcww1/turmite-highway-atlas/blob/v1.19.0/METHODS.md#period-1772">Reproduction</a></p>
<script type="application/json" id="stride-data">{json.dumps(counts,separators=(",",":"))}</script><script src="../stride.js"></script></section>"""
