"""Generate the offline comparison of the fifteen period-412 orders."""
import csv,json
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec

BASE="data/family-24/period-412"
ROOT=Path(__file__).resolve().parents[1]


def read(path):
    with (ROOT/BASE/path).open() as f:
        return list(csv.DictReader(f))


def study():
    spec=spec_from_file_location("six",(ROOT/BASE).parent/"realisation/six.py")
    six=module_from_spec(spec)
    spec.loader.exec_module(six)
    fixed=read("fixed.csv")
    bounds=read("bounds.csv")
    hits=read("witnesses.csv")
    old={r["traversal_id"] for r in read("../realisation/six.csv")}
    screen=read("screen.csv")
    rows=[]
    buttons=[]
    allrules=[]
    data=[]
    def proof(r):
        return "Small"+r["length"]+"x"+r["path"]
    def split(d):
        return "("+", ".join(map(str,d))+")"
    def metrics(r):
        return "".join(f"<td>{int(r[k]):,}</td>" for k in ("path","pose","full","time"))
    for i,(r,cap,turns) in enumerate(zip(fixed,bounds,six.cycles()[:15],strict=True)):
        d=six.splits[i]
        u=six.flip(d)
        f=len(six.first(d))
        status="Earlier" if r["traversal_id"] in old else "New"
        group=sorted((a for a in hits if int(a["order"])==i),key=lambda a:(a["rule"]!=r["rule"],int(a["length"]),int(a["path"])))
        button=" ".join(map(str,d))
        mark='<span aria-hidden="true">●</span>' if status=="New" else ""
        buttons.append(f'<button type="button" data-order="{i}" aria-pressed="false" aria-label="{split(d)}, {status}">{button}{mark}</button>')
        rows.append(f"""<tr data-line="{i}"><th scope="row"><a href="#pick-{i}">{split(d)}</a></th><td>{split(u)}</td>
<td>{f} + {412-f}</td><td>{status}</td><td>{len(group)}</td>
<td><a href="{BASE}/{proof(r)}/plate.png">{int(r['path']):,}</a></td>
<td><a href="{BASE}/{proof(r)}.lean">{int(r['time']):,}</a></td>
<td><a href="{BASE}/Bound{i:02}.lean">{cap['B']}</a></td></tr>""")
        listing=[]
        for q in group:
            link=f"{BASE}/{proof(q)}"
            listing.append(f"""<tr><th scope="row"><a href="{link}/plate.png">{q['length']}</a></th>
<td><code>{q['rule']}</code></td>{metrics(q)}
<td><a href="{link}.lean">Proof</a> · <a href="{link}.txt">Audit</a> · <a href="{link}/trace.csv">Trace</a> · <a href="{link}/window.csv">Window</a></td></tr>""")
        allrules.append(f"""<details id="pick-{i}"><summary>{split(d)} and {split(u)} · {len(group)} rules</summary>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Literal rules for {split(d)}">
<table><thead><tr><th>Letters</th><th>Rule</th><th>Path</th><th>Pose</th><th>Full read</th><th>Proved from</th><th>Files</th></tr></thead>
<tbody>{''.join(listing)}</tbody></table></div></details>""")
        data.append(dict(turns=turns,first=f,status=status,lower=cap["B"],cases=[
            {k:q[k] for k in ("rule","a","b","c","path","pose","full","time","dx","dy")} for q in group]))
    survey=''.join(f"""<tr><th scope="row">{r['length']}</th>"""+''.join(f"<td>{int(r[k]):,}</td>" for k in ("tested","clocks","sparse_reruns","confirmed"))+"</tr>" for r in screen)
    return f"""<p class="breadcrumb"><a href="studies.html#geometry">Studies</a> · <a href="family24.html">24 edges</a> · <a href="realisation.html">Build a rule</a></p>
<h1>All 15 period-412 orders</h1>
<p>The same 24-edge highway can be traversed in 15 orders in this family. <strong>All 15 occur from blank at length 55.</strong> Lean also proves that every order occurs at every primitive rule length from 108 onwards.</p>
<p><a href="#orders412">Order table</a> · <a href="#history412">How the search worked</a> · <a href="#files412">116 plates and proofs</a> · <a href="{BASE}/AllFifteen.lean">Combined theorem</a> · <a href="PERIOD412.md">Report</a></p>
<section class="sr-console" id="lab412" hidden>
<div class="six-layout">
<div>
<h2>Choose a first block</h2>
<div class="six-choices" aria-label="First block counts">{''.join(buttons)}</div>
<p class="six-caption"><span>●</span> Nine orders first recorded from blank in this edition. The other six appeared in v1.41.0.</p>
<h3 id="pair412"></h3>
<p id="numbers412"></p>
<label for="carrier412">Verified rule · letters and path onset</label>
<select id="carrier412"></select>
<code id="word412"></code>
<div class="six-links"><a id="save412" download>Download rule</a> · <a id="build412">Build a longer rule</a></div>
</div>
<div>
<svg id="walk412" viewBox="0 0 432 350" role="img" aria-label="One two-block traversal"></svg>
<div class="six-status"><strong id="tick412"></strong><span id="head412"></span></div>
<input type="range" id="phase412" min="0" max="412" value="178" aria-label="Moves completed">
<div class="sr-lengths" id="steps412"><button data-go="0">Start</button><button data-go="back" aria-label="Previous move">−1</button><button data-go="boundary">Block 2</button><button data-go="next" aria-label="Next move">+1</button><button data-go="412">End</button></div>
</div></div>
<p class="six-caption">The view starts at the block with <i>a</i> = 0, facing east. Teal shows the first block and orange the second. The pale line shows the full walk. Change order at the same move to compare positions.</p>
<div class="six-facts" id="facts412"></div>
<p id="source412"></p>
<div class="six-links" id="links412"></div>
</section>
<script type="application/json" id="data412">{json.dumps(data,separators=(',',':'))}</script>
<script defer src="period412.js"></script>
<h2 id="orders412">One length, every order</h2>
<p>Each pair of triples gives the square counts for two consecutive blocks. Swapping them changes the starting phase. The table shows one 55-letter witness per order. Select its path onset for the plate, its proof clock for the blank proof or the last column for the guarantee at every length from that bound onwards.</p>
<div class="sr-scroll" role="region" tabindex="0" aria-label="All 15 orders">
<table><thead><tr><th>First</th><th>Second</th><th>Block moves</th><th>In atlas</th><th>Rules</th><th>Path onset</th><th>Proved from</th><th>All lengths from</th></tr></thead><tbody>{''.join(rows)}</tbody></table></div>
<p>“Rules” counts this search across lengths 51–55. “New” refers to the blank order in this atlas. The seeded family and the drawing were already known. The bounds are sufficient, and shorter witnesses can exist.</p>
<h2 id="history412">Three cells identify the order</h2>
<p>Count departures without wrapping the colours. At a valid entrance facing east, the counts at (−4, −3), (−2, −5) and (3, −3) are <strong>18 − <i>a</i>, 19 − <i>b</i> and 4 − <i>c</i></strong>. These three numbers identify the split. We then check the entire required history on all thirteen protected rays, including the empty cells ahead.</p>
<p><a href="{BASE}/Readout.lean">Three-cell formula for every reference length</a> · <a href="realisation.html#make-order">Inspect the required counts</a></p>
<div class="sr-scroll" role="region" tabindex="0" aria-label="Bounded screen">
<table><thead><tr><th>Letters</th><th>Words</th><th>Clocks per word</th><th>Sparse reruns</th><th>Confirmed</th></tr></thead><tbody>{survey}</tbody></table></div>
<p>We screened primitive words with the required 33-letter opening. Every run that reached the fast grid’s safety margin was repeated on a sparse grid. The search windows limit what we can say about missed words. All positive cases have separate Lean proofs from blank.</p>
<h2 id="files412">116 plates and blank proofs</h2>
<p>Open a group and choose a word length for its plate. The three onset clocks are computational measurements. The proof clock is the verified entrance. <a href="{BASE}/witnesses.csv">All records</a> · <a href="{BASE}/screen.csv">Screen totals</a> · <a href="{BASE}/kernel.txt">Kernel replay</a></p>
<div class="six-groups">{''.join(allrules)}</div>"""
