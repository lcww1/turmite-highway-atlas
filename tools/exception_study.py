"""Single-right classification and three physical records, with a length lookup."""
import csv
import json
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
FOLDER = "data/single-right/exceptions"
UPSTREAM = "https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd"
LEAN = UPSTREAM+"/TurmiteLean/Highways/SingleRight"
DOCS = UPSTREAM+"/docs"


def load(name):
    with (BASE/FOLDER/(name+".csv")).open() as f:
        return [{k:(int(v) if k not in ("shape_id","lean_status","traversal_id") and not k.endswith("sha256") else v)
                 for k,v in r.items()} for r in csv.DictReader(f)]


def study():
    records = load("certificates")
    rows = load("classification")
    info = []
    for r in rows:
        info.append([r["lean_status"]=="verified", r["period"], r["step"], r["dx"], r["dy"],
                     [r[k] for k in "abc"], [r[k] for k in "ABC"], r["first_moves"], r["second_moves"]])
    lines,plates = [],[]
    for z in records:
        n = z["n"]
        row = rows[n-7]
        p = z["period"]
        data = f"{FOLDER}/{n}"
        lines.append(f'<tr><th scope="row"><a href="#n{n}">{n}</a></th><td>{p:,}</td>'
                     f'<td>({z["dx"]:+}, {z["dy"]:+})</td><td>{z["path"]:,}</td><td>{z["pose"]:,}</td>'
                     f'<td>{z["full"]:,}</td><td>{z["full"]-z["path"]:,}</td></tr>')
        module = "Blank65" if n==65 else f"Checked{n}"
        plates.append(f"""<section id="n{n}"><h2>Length {n} · {p:,} moves</h2>
<p>The first block takes {row['first_moves']:,} moves with counts {tuple(row[k] for k in 'abc')}. The second takes {row['second_moves']:,} with {tuple(row[k] for k in 'ABC')}. The survey entrance at {z['entrance']:,} is {z['phase']:,} moves into the full cycle. The propagation check also succeeds at {z['witness']:,}.</p>
<a class="shape-plate" href="{data}/plate.png"><img src="{data}/plate.png" width="1000" height="470" alt="Length {n} from blank. Twelve periods with the final period highlighted, then one enlarged period."></a>
<p><a href="{data}/trace.csv">Physical period</a> · <a href="{data}/window.csv">Onset window</a> · <a href="{DOCS}/single_right_blank_data/{n}.csv">Earlier trace</a> · <a href="{LEAN}/{module}.lean">Lean blank-start proof</a> · <a href="#lookup" data-length="{n}">Inspect the two blocks</a></p></section>""")
    return f"""<p class="breadcrumb"><a href="studies.html#families">Studies</a> · <a href="single-right.html#classification">Single-right highways</a></p>
<h1>Three exceptions on the same 24 edges</h1>
<p>Write <i>n</i> − 2 left turns, then R and L. Start on a blank grid facing north. At lengths <strong>65, 143 and 283</strong> the least period is <strong>80<i>n</i> − 68</strong>. Each follows the <a href="shapes/a4f247deee76e60d0f99.html">24-edge drawing of LLLRL</a>, whose period is just 332. The familiar 56<i>n</i> − 52 family follows a <a href="shapes/91bc7006e78512e53b53.html">20-edge drawing</a>.</p>
<p><a href="#lookup">Look up a length</a> · <a href="#mechanism">Count square circuits</a> · <a href="#scope">What Lean proves</a> · <a href="#n65">65</a> · <a href="#n143">143</a> · <a href="#n283">283</a></p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Exact onset clocks"><table>
<thead><tr><th>Length</th><th>Period</th><th>Drift (E, N)</th><th>Path onset</th><th>With heading</th><th>Full event</th><th>Delay</th></tr></thead>
<tbody>{''.join(lines)}</tbody></table></div>
<p>All clocks count completed moves. Each onset gives the first permanent repeat of position, then position and incoming heading, then both with the colour read. The delay runs from path onset to full onset. The later block entrance is a convenient start for the proof.</p>
<h2 id="lookup">Which period and which proof?</h2>
<p>Explore the literal blank start for any integer <i>n</i> ≥ 7. The <a href="{FOLDER}/classification.csv">683-row table</a> covers lengths through 689. At 690 and above, a single symbolic calculation supplies the entrance.</p>
<section class="sr-console" id="exception-lab" hidden style="overflow-wrap:anywhere">
<div class="sr-lengths"><label>Length <input type="text" inputmode="numeric" id="length-input" size="6" value="65" style="font:inherit;padding:7px;width:7em"></label>
{''.join(f'<button type="button" data-length="{n}">{n}</button>' for n in [7,9,27,41,45,65,143,283,690])}</div>
<div aria-live="polite"><h3 id="period-result"></h3><p id="proof-result"></p></div>
<div id="split-view"><p id="entrance-result"></p>
<p>Each bar counts complete left-turn squares after one right turn. Compare the same turn in both blocks by moving the slider. The rows share a scale.</p>
<div id="block-rows"></div>
<label for="turn-index">Right turn within each block</label>
<input type="range" min="1" max="29" value="10" id="turn-index">
<output id="turn-counts" for="turn-index" style="display:block;margin:6px 0 0"></output>
<p id="period-sum"></p><a href="#n65" id="entry-plate">Open this plate</a></div></section>
<script type="application/json" id="classification-data">{json.dumps(info,separators=(',',':'))}</script>
<script defer src="exceptions.js?v=length39"></script>
<h2 id="mechanism">Why the period changes</h2>
<p>At length five, outside the survey range, <a href="family24.html">LLLRL reaches this same 29-right-turn mechanism</a> from blank. The two blocks take 158 and 174 moves.</p>
<p>Every four successive left turns trace a square and restore the head’s pose. Divide each run of left turns after a right turn into complete squares plus a remainder. The three adjustable counts in a block determine the next block.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Two block mechanisms"><table>
<thead><tr><th>Per block</th><th>Next counts after (<i>a</i>, <i>b</i>, <i>c</i>)</th><th>Squares in two blocks</th><th>Other moves</th><th>Two-block period</th></tr></thead>
<tbody><tr><td>21 rights</td><td>(n−2−a, n−4−b, n−6−c)</td><td>14n − 30</td><td>68</td><td>56n − 52</td></tr>
<tr><td>29 rights</td><td>(n−5−a, n−4−b, n−2−c)</td><td>20n − 40</td><td>92</td><td>80n − 68</td></tr></tbody></table></div>
<p>The second mechanism adds 20 square circuits per extra letter. Its 58 right turns and 34 remaining left turns account for 92 moves. Thus 4(20<i>n</i> − 40) + 92 = 80<i>n</i> − 68.</p>
<p>The two blocks translate the head by two cells on each axis. A shorter generator would have to halve that translation and the period. Identical halves would require both <i>n</i> − 5 and <i>n</i> − 4 to be even. Consecutive integers cannot satisfy both conditions. The <a href="single-right.html">balanced finite seeds</a> use the other mechanism.</p>
<h2 id="scope">How far does the proof go?</h2>
<p>The <a href="{DOCS}/single_right_blank.md">computer-assisted survey</a> found these three exceptions. The <a href="{DOCS}/single_right_finite.md">earlier reduction</a> settled 75 cases through length 689 and every length from 690 on. The <a href="https://github.com/lcww1/turmite-lean/tree/311e11f12348f532ba13474dce2472d72ba96df5/studies/short-sweep/classification">two later proof batches</a> add 24 and 16 cases, six in common. Their union covers 109 of 683 lengths. The <a href="https://github.com/lcww1/turmite-lean/tree/c4ed13bae311e7c92715c306a3c8eda235ba4492/studies/short-sweep/advance/classification">joint proof and two further lengths, 41 and 45</a>, followed by <a href="https://github.com/lcww1/turmite-lean/tree/c4ed13bae311e7c92715c306a3c8eda235ba4492/studies/short-sweep/advance/nine">length 9</a>, raised this to 112. The <a href="sweep-decisions.html#single">five proofs</a> for lengths 61, 38, 55, 48 and 42 raised it to 117.</p>
<p>Lean now proves the least period from blank at <a href="https://github.com/lcww1/turmite-lean/tree/df242e39acfbe490ee79e30c073f7218f9e60a95/studies/single-right-seven">seven more lengths</a> (20, 24, 26, 31, 43, 51 and 52). A further <a href="https://github.com/lcww1/turmite-lean/tree/c5168c6bf22141493dc2348265ffd9e221f6725f/studies/single-right-39">proof at length 39</a> establishes least period 2,132 with displacement (2, −2). That brings the total to <strong>125 of 683</strong>. The <a href="{FOLDER}/pending.csv">558 remaining cases</a> include <a href="{FOLDER}/pending-low.csv">18 below 65</a>. The first-exception claim remains open.</p>
<p><a href="sweep-results.html#single-right">Why the first position precedes the repeating read</a> · <a href="data/sweep/single-right/all.csv">59 onset records</a> · <a href="https://github.com/lcww1/turmite-lean/blob/c5168c6bf22141493dc2348265ffd9e221f6725f/studies/single-right-39/After39.lean">Reduction in Lean</a></p>
<p>The atlas reconstructed both blocks and the signed drift for all 683 recorded entrances. For the three exceptional lengths it also walked from blank twice, compared every departure with the earlier records and checked propagation and leastness. These studies sit outside the 1–16 coverage totals.</p>
<p><a href="{LEAN}/FiniteProgress.lean#L67">Formal scope</a> · <a href="{LEAN}/Three.lean">Three exceptional periods</a> · <a href="{LEAN}/SecondPattern.lean">Square counts</a> · <a href="{LEAN}/SecondHighway.lean">Leastness</a></p>
{''.join(plates)}
<h2>Reproduce the comparison</h2>
<p><a href="{FOLDER}/certificates.csv">Atlas certificates</a> · <a href="{FOLDER}/exception_onsets.csv">Earlier onset data</a> · <a href="data/single-right/extended/entrances.csv">Entrance survey</a> · <a href="tools/verify_exceptions.py">Verification code</a> · <a href="https://github.com/lcww1/turmite-highway-atlas/blob/v1.32.0/METHODS.md#three-single-right-exceptions">Methods</a></p>"""
