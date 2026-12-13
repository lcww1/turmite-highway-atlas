"""Count crossings per diagonal gap in a fixed orientation for three physical walks."""
from collections import Counter
from pathlib import Path
from verify_extensions import table

ROOT = Path(__file__).resolve().parents[1]
WORDS = ("LLRRLRLRL", "LLRRLRLRLRRLL", "LLLLLLLRRRL")


def bands(w):
    # Fold signed drift to the NE quadrant without interchanging coordinates.
    sx,sy = [(1,-1),(-1,1),(1,1)][WORDS.index(w)]
    path = [(sx*x,sy*y) for _,x,y,h,c in table(ROOT/"data/traces"/(w+".csv"))]
    path.append((path[0][0]+2,path[0][1]+2))
    counts = Counter((min(y-x,v-u),y==v) for (x,y),(u,v) in zip(path,path[1:]))
    lo = min(k for k,h in counts)
    assert len(counts)==32
    values = []
    for k in range(lo,lo+16):
        assert counts[k,True]==counts[k,False]>0
        values.append(2*counts[k,True])
    return values


def panel():
    a,b,c = map(bands,WORDS)
    assert [sum(row) for row in (a,b,c)]==[268,288,620]
    assert [c[i]-a[i] for i in [6,7]]==[58,56]
    bars,rows = [],[]
    for i,(u,v,w) in enumerate(zip(a,b,c),1):
        bars.append(f'<button type="button" data-cross="{u},{v},{w}" aria-pressed="false" '
                    f'aria-label="Gap {i}, counts {u}, {v}, {w}">'
                    +''.join(f'<span style="height:{t/76*100:.3f}%"></span>' for t in (u,v,w))+'</button>')
        rows.append(f'<tr><td>{i}</td><td>{u}</td><td>{v}</td><td>{w}</td><td>{w-u:+d}</td></tr>')
    return f"""<section id="crossings"><h2>Where do the extra 352 moves go?</h2>
<p>All three walks advance by two spatial repeats per period, two cells along each axis. The shortest takes 268 moves, the next 288 and the longest 620. The last two plates show the same edge set as the first, in their actual orientations.</p>
<div class="cross-plates"><a href="../index.html#{WORDS[1]}"><img src="../images/{WORDS[1]}.png" width="1000" height="470" alt="288 moves, west and north">{WORDS[1]} · 288 moves</a>
<a href="../index.html#{WORDS[2]}"><img src="../images/{WORDS[2]}.png" width="1000" height="470" alt="620 moves, east and north">{WORDS[2]} · 620 moves</a></div>
<p>For counting, reflect southward or westward coordinates so that all three walks advance northeast. Number the 17 diagonal lines by increasing north minus east. Every move crosses one of the 16 gaps between them. Each column counts both directions across a gap.</p>
<div id="cross-tool" hidden><p>Choose a gap to compare the three periods. Left to right in each group, the bars show <b>268</b>, <b>288</b> and <b>620</b> moves.</p>
<div id="cross-bars">{''.join(bars)}</div><output id="cross-count"></output></div>
<p>Gaps 7 and 8 account for 114 of the 352 extra moves, nearly a third. Gap 2 is the only one crossed less often by the 620-move ant. The 288-move walk redistributes crossings too. It crosses gap 4 just 12 times against 26 in the shorter walk.</p>
<details><summary>All 16 crossing counts</summary><div class="sr-scroll"><table>
<thead><tr><th>Gap</th><th>268</th><th>288</th><th>620</th><th>620 − 268</th></tr></thead>
<tbody>{''.join(rows)}</tbody><tfoot><tr><th>Total</th><th>268</th><th>288</th><th>620</th><th>+352</th></tr></tfoot></table></div></details>
<p><a href="../eleven.html#{WORDS[2]}">The 619-move colour delay</a> · <a href="../thirteen.html#{WORDS[1]}">The thirteen-letter match</a> · <a href="../data/eleven/earlier-268.json">Earlier cycle</a></p>
<script src="../balance.js"></script></section>"""
