"""Render the study of blank inputs selecting 29-right traversals."""
from collections import Counter
import csv,json
from pathlib import Path

BASE = "data/family-24/selection"
ROOT = Path(__file__).resolve().parents[1]
ORDER = [(158,174),(166,166),(174,158),(182,150)]


def study():
    with (ROOT/BASE/"rules.csv").open() as f:
        rows=list(csv.DictReader(f))
    counts=Counter(int(r["c"]) for r in rows)
    first=min(rows,key=lambda r:int(r["path"]))
    shared="LLLRL"*5+"LLLL"
    examples=[]
    for c,(a,b) in enumerate(ORDER):
        i,row=next((i,r) for i,r in enumerate(rows)
                   if r["n"]=="46" and r["rule"].startswith(shared) and int(r["c"])==c)
        word=row["rule"]
        examples.append(f'''<tr><th scope="row"><a data-example="{i}" href="{BASE}/{word}/plate.png">{a} + {b}</a></th>
<td><code>{word[29:]}</code></td><td>{int(row['path']):,}</td></tr>''')
    cards=[]
    for i,r in enumerate(rows):
        w=r["rule"]
        where=f"{BASE}/{w}"
        c=int(r["c"])
        cards.append(f'''<tr id="case-{i}"><th scope="row"><a href="{where}/plate.png" data-case="{i}" class="pick-rule">{r['n']} · {int(r['path']):,}</a></th><td>{c}</td><td><code>{w}</code></td><td>{int(r['pose']):,}</td><td>{int(r['full']):,}</td><td>({r['dx']}, {r['dy']})</td><td><a href="{where}/plate.png">Plate</a> · <a href="{where}/trace.csv">Trace</a></td></tr>''')
    buttons=''.join(f'<button type="button" data-c="{c}">{a} + {b} · {counts[c]}</button>' for c,(a,b) in enumerate(ORDER))
    return f"""<p class="breadcrumb"><a href="studies.html#geometry">Studies</a> · <a href="family24.html">The 24-edge drawing</a></p>
<h1>Which order does a blank start choose?</h1>
<p><strong>All four 332-move orders occur from blank.</strong> The five-letter rule <a href="index.html#LLLRL">LLLRL</a> chooses 158 + 174. We found {len(rows)} longer primitive words whose blank paths collectively realise all four orders. Each has the same 24 edges per spatial repeat.</p>
<p><a href="#read">Read the three cells</a> · <a href="#miss">The length-56 near miss</a> · <a href="#results">Every new certificate</a> · <a href="SELECTION.md">Method and evidence</a></p>
<section class="sr-console" id="selection" hidden>
<h2>Compare the blank starts</h2>
<p>Choose an order. The final number on each button counts its longer rules. Each plate starts at full-event onset, with north up.</p>
<div class="sr-lengths" id="orders24">{buttons}</div>
<label for="word24">Rule length and path onset</label>
<select id="word24"></select>
<div aria-live="polite"><code id="chosen24"></code><p id="clocks24"></p></div>
<a id="plateLink24"><img id="proof24" alt="Twelve translated repeats and a single period"></a>
<p><a id="cycle24">Compare these two blocks</a> · <a id="trace24">All 332 departures</a> · <a id="window24">Check the onset</a></p>
</section>
<script id="selectionData" type="application/json">{json.dumps(rows,separators=(',',':'))}</script>
<script defer src="selection.js"></script>
<h2>Same first 1,614 moves, four different outcomes</h2>
<p><a href="multiplicity.html#switches">See the last move at which a suffix change can select a different order.</a></p>
<p>These four 46-letter rules begin with the same 29 letters, <code class="prefix24">{shared}</code>. At move 1,614 the head faces north at (−1, −3) and reads colour 29 for the first time. The remaining letters can change its approach. Once the highway settles, none of the four walks reads a colour higher than 26.</p>
<div class="sr-scroll" role="region" aria-label="Four rules sharing the first 29 letters" tabindex="0"><table><thead><tr><th>Order</th><th>Last 17 letters</th><th>Path onset</th></tr></thead><tbody>{''.join(examples)}</tbody></table></div>
<h2 id="read">Three cells identify a traversal</h2>
<p>Start with the literal rule L<sup>n−2</sup>RL. In the local frame, put the head at the origin facing east. At a certified block start, read the old colours <i>u, v, w</i> at (−3, −2), (−1, −4) and (3, −2). The first block’s counts are</p>
<p class="selection-formula"><b>a</b> = n − 4 − u &nbsp; <b>b</b> = n − 3 − v &nbsp; <b>c</b> = n − 2 − w</p>
<p>The second block takes the complementary counts. Swapping the blocks moves the starting point on the same cycle. Lean proves that three readings suffice from length six and no two fixed sites distinguish all the standard seeds. At length five, <i>a</i> is always zero and two readings are optimal.</p>
<div class="sr-scroll" role="region" aria-label="Four single-right choices" tabindex="0"><table><thead><tr><th>Length</th><th>Block start</th><th>Read u, v, w</th><th>First split</th><th>Complement</th><th>Moves</th></tr></thead><tbody>
<tr><td>5</td><td>8,817,704,198</td><td>1, 1, 3</td><td>0, 1, 0</td><td>0, 0, 3</td><td>158 + 174</td></tr>
<tr><td>65</td><td>535,619,822</td><td>1, 4, 60</td><td>60, 58, 3</td><td>0, 3, 60</td><td>2,798 + 2,334</td></tr>
<tr><td>143</td><td>12,885,009,212</td><td>139, 2, 1</td><td>0, 138, 140</td><td>138, 1, 1</td><td>6,238 + 5,134</td></tr>
<tr><td>283</td><td>52,119,439,389</td><td>4, 280, 0</td><td>275, 0, 281</td><td>3, 279, 0</td><td>12,382 + 10,190</td></tr>
</tbody></table></div>
<p>The blank replay found only those four lengths from 5 through 689. The proof of the ordinary period for all lengths from 690 excludes further cases above that range. The finite exclusion still uses computation. <a href="{BASE}/survey.csv">685 replays</a> · <a href="{BASE}/cells.csv">Visits in the protected region</a> · <a href="{BASE}/Selector.lean">Lean proof</a></p>
<h2 id="miss">Length 56 follows a full cycle, then breaks away</h2>
<p>At move 419,094,913 the three readings predict (1, 51, 1). The path matches all 4,412 turns and continues for another 894. Just one cell in the protected region disagrees with the predicted entrance at the translated return. The head reaches (−32, −253) facing west at move 419,100,219.</p>
<div class="f24-panels"><div><h3>Blank orbit · right turn</h3><p>Colour 54 sends the head north. The orbit later takes the ordinary period 3,084.</p></div><div><h3>One-cell test · left turn</h3><p>At the first marker, change that cell from 1 to 55. It then reads 52 here. The modified state satisfies the full entrance test at the preceding return and continues with period 4,412.</p></div></div>
<p>The three readings identify the order once the whole entrance is certified. The rest of the region determines whether that order persists. <a href="{BASE}/miss56.csv">Inspect the physical departures</a></p>
<h2 id="results">{len(rows)} longer rules from blank</h2>
<p>For each order, the busiest fresh cell makes 27 departures. This forces the same first 27 letters of the repeated rule. We screened 1,048,573 compatible primitive words through length 46, with one million possible aligned starts per word. Each positive passed a full translated-ray check and an independent forward replay. Later entrances remain possible.</p>
<p>The earliest path onset in this batch is <strong>{int(first['path']):,}</strong>. Here <i>c</i> labels the reference split (0, 1, <i>c</i>). Select a path onset to open its plate. The times count completed moves.</p>
<div class="sr-scroll" role="region" aria-label="Certified longer words" tabindex="0"><table><thead><tr><th>Length · path</th><th>c</th><th>Literal rule</th><th>Pose</th><th>Full event</th><th>Drift</th><th>Evidence</th></tr></thead><tbody>{''.join(cards)}</tbody></table></div>
<p>These are separate study records. The original 132-walk census remains available for comparison. <a href="{BASE}/rules.csv">All certificates</a> · <a href="{BASE}/screen.csv">Search by length</a> · <a href="tools/verify_selection.py">Verification code</a> · <a href="SOURCES.md#blank-start-traversal-orders">Sources</a></p>"""
