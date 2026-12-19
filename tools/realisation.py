"""Build a blank-start order explorer with local data for offline use."""
from pathlib import Path
from collections import Counter
import csv,json

BASE = "data/family-24/realisation"
ROOT = Path(__file__).resolve().parents[1]
LARGE = "data/family-24/multiplicity"


def rows(file):
    with (ROOT/BASE/file).open() as f:
        return list(csv.DictReader(f))


def study():
    big = rows("../multiplicity/rules.csv")
    designs = rows("designs.csv")
    six = rows("six.csv")
    ps = [r for r in rows("prefixes.csv") if r["n"]!="6"] + rows("../period-412/bounds.csv") + rows("../period-492/bounds.csv") + rows("../period-572/bounds.csv") + rows("../period-652/bounds.csv") + rows("../central-732/bounds.csv") + rows("../period-812/bounds.csv") + rows("../period-892/bounds.csv") + rows("../period-972/bounds.csv") + rows("../period-1052/bounds.csv") + rows("../period-1132/bounds.csv") + rows("../period-1212/bounds.csv") + rows("../period-1292/bounds.csv")
    fixed = rows("../period-412/fixed.csv")
    short = {n:rows(f"../period-492/fixed{n}.csv") for n in range(5,8)}
    prior=rows("../period-572/fixed8.csv")
    short[8]=rows("../period-652/fixed8.csv")
    short[9]=rows("../period-652/fixed9.csv")
    short[12]=rows("../period-892/fixed12.csv")
    short[17]=rows("../period-1292/fixed17.csv")
    short[16]=rows("../period-1212/fixed16.csv")
    short[15]=rows("../period-1132/fixed15.csv")
    short[14]=rows("../period-1052/fixed14.csv")
    short[13]=rows("../period-972/fixed13.csv")
    short[11]=rows("../period-812/fixed11.csv")
    short[10]={int(q["order"]):q for q in rows("../central-732/fixed10.csv")}
    fresh={q["order"] for q in rows("../central-732/witnesses.csv")}
    sizes12=rows("../period-892/lengths.csv")
    sizes17=rows("../period-1292/lengths.csv")
    sizes16=rows("../period-1212/lengths.csv")
    sizes15=rows("../period-1132/lengths.csv")
    sizes14=rows("../period-1052/lengths.csv")
    sizes13=rows("../period-972/lengths.csv")
    sizes11=rows("../period-812/lengths.csv")
    sizes=rows("../central-732/lengths.csv")
    shorter=rows("../period-572/fixed6.csv")
    for r in ps:
        n=int(r["n"])
        if n in short:
            a,b,c=[int(r[z]) for z in "abc"]
            j=(a*(n-3)+b)*(n-1)+c
            idx=min(j,(n-4)*(n-3)*(n-1)-1-j)
            r["direct"]=[short[n][idx]["rule"],short[n][idx]["path"]]
        if n in (10,11,12,13,14,15,16,17):
            r["folder"]="central-732/" if r["order"] in fresh else "period-732/"
            if n==11:r["folder"]="period-812/"
            if n==12:r["folder"]="period-892/"
            if n==17:r["folder"]="period-1292/"
            if n==16:r["folder"]="period-1212/"
            if n==15:r["folder"]="period-1132/"
            if n==14:r["folder"]="period-1052/"
            if n==13:r["folder"]="period-972/"
            info=(sizes17 if n==17 else sizes16 if n==16 else sizes15 if n==15 else sizes14 if n==14 else sizes13 if n==13 else sizes12 if n==12 else sizes11 if n==11 else sizes)[idx]
            r["smaller"]=list(map(int,info["isolated"].split()))+list(range(int(info["earliest_contiguous"]),int(r["B"])))
            r["allFrom"]=info["earliest_contiguous"]
            r["isolated"]=info["isolated"].split()
        if n==8 and len(prior[idx]["rule"])==73:
            r["earlier"]=[prior[idx]["rule"],prior[idx]["path"]]
        if r["n"]=="6":
            row=fixed[int(r["order"])]
            r["extra"]=[shorter[idx]["rule"],shorter[idx]["path"]]
            r["fixed"]=row["rule"]
            r["proof55"]="Small55x"+row["path"]
    times = rows("segments.csv")
    covered = len({(p["n"], min(tuple(int(p[i]) for i in "abc"),
                  tuple(int(p["n"])-int(p[i])-k for i,k in zip("abc",[5,4,2])))) for p in ps})
    def table(records):
        tr=[]
        for r in records:
            n = int(r.get("n",6))
            length = len(r["rule"])
            stem = (f"Carrier{length}" if n>6 else f"Small{length}x{r['path']}")
            folder = f"{LARGE}/{n}-{r['index']}" if n>6 else f"{BASE}/{stem}"
            split = ", ".join(r[i] for i in "abc")
            first = 28*(n-2)+8*sum(int(r[i]) for i in "abc")+66
            key = "-".join([str(n),*(r[i] for i in "abc")])
            tr.append(f"""<tr><th scope="row"><a href="{folder}/plate.png">{length:,}</a></th>
<td><a href="#make-order" data-choice="{key}">({split})</a></td>
<td>{first:,} + {int(r['period'])-first:,}</td><td>{int(r['path']):,}</td>
<td>{int(r['certified_from']):,}</td><td><a href="{BASE}/{stem}.lean">Lean</a> · <a href="{BASE}/{stem}.txt">Audit</a> · <a href="{folder}/trace.csv">Trace</a> · <a href="{folder}/window.csv">Onset</a></td></tr>""")
        return f"""<div class="sr-scroll" role="region" aria-label="Blank proof and computational onset" tabindex="0">
<table><thead><tr><th>Letters · plate</th><th>First split</th><th>Block moves</th><th>Path onset</th><th>Proved from</th><th>Evidence</th></tr></thead><tbody>{''.join(tr)}</tbody></table></div>"""
    return f"""<p class="breadcrumb"><a href="studies.html#geometry">Studies</a> · <a href="family24.html">24 edges</a> · <a href="multiplicity.html">Departure counts</a></p>
<h1>Choose a traversal from blank</h1>
<p>Choose a pair of blocks on the 24-edge drawing. The grid shows the earlier departures needed at each cell. Where we have a blank start, you can build a primitive rule of any sufficiently large length for that order.</p>
<p><a href="#five-proofs">Five larger proofs</a> · <a href="#first-free">The first free turn</a> · <a href="#six-proofs">Length six</a> · <a href="#designs">Five constructed rules</a> · <a href="REALISATION.md">Mathematics and reproduction</a></p>
<section class="sr-console" id="make-order" hidden>
<h2>Build a rule</h2>
<div class="make-fields">
<label>Reference length <i>n</i><input id="ref-n" type="number" min="5" max="1000000" value="5"></label>
<label>Count <i>a</i><input id="ref-a" type="number" min="0" value="0"></label>
<label>Count <i>b</i><input id="ref-b" type="number" min="0" value="1"></label>
<label>Count <i>c</i><input id="ref-c" type="number" min="0" value="3"></label>
</div>
<label class="make-known">Recorded orders <select id="known-orders"></select></label>
<p id="make-note" aria-live="polite"></p>
<div id="make-detail" class="make-detail">
<div><div id="target-stage" class="sr-lengths"><button type="button" aria-pressed="true">Entrance</button><button type="button" aria-pressed="false">Earlier target</button></div>
<svg id="make-grid" viewBox="0 0 370 346" role="img" aria-label="Prior departures on the protected diagonals"></svg>
<p class="caption" id="target-description"></p>
<a id="target-save" download>Download required history</a> · <a href="period572.html#approach572">Why three squares?</a>
<script type="application/json" id="target-panel">{json.dumps([r for r in rows("../period-572/field.csv") if r["stage"]=="reduced"],separators=(',',':'))}</script></div>
<div><h3 id="make-period"></h3><p id="make-pair"></p><p id="make-branch"></p>
<div id="make-download"><p id="make-source"></p>
<p><a id="make-proof"></a> · <a href="{BASE}/prefixes.csv">Source history</a></p>
<label>New word length <input id="make-size" type="number" max="1000000"></label>
<p id="make-reason"></p>
<textarea id="make-word" readonly rows="4" aria-label="Complete primitive word"></textarea>
<a id="make-save" class="save-word" download>Download L/R word</a></div>
</div></div>
</section>
<script id="make-data" type="application/json">{json.dumps(ps,separators=(',',':'))}</script>
<script defer src="realisation.js"></script>
<p>The builder covers {covered} orders. <a href="period1292.html">All 1,456 orders at seventeen.</a> <a href="period1212.html">All 1,170 orders at sixteen.</a> <a href="period1132.html">All 924 orders at fifteen.</a> <a href="period1052.html">All 715 orders at fourteen.</a> <a href="period972.html">All 540 orders at thirteen.</a> <a href="period892.html">All 396 orders at twelve.</a> <a href="period812.html">All 280 orders at eleven.</a> <a href="period732.html">All 189 orders at ten.</a> <a href="period652.html">Explore all 120 orders at nine.</a> <a href="period492.html">Compare the 36 orders at seven and the shorter rules at five and six.</a> <a href="period572.html">Inspect all 70 orders at eight and both approaches.</a> At reference lengths five through eight, Lean verifies the length bounds directly. At larger lengths, the bounds use recorded visit counts and the general extension theorem. Changing the block taken first only moves the starting phase. The construction keeps the required prefix and fills any extra positions with L. If this gives a repeated word, switching the final extra letter to R guarantees a primitive word. <a href="{BASE}/prefixes.csv">Earlier prefixes</a> · <a href="data/family-24/period-412/bounds.csv">Period-412 bounds</a> · <a href="data/family-24/period-492/bounds.csv">Period-492 bounds</a> · <a href="data/family-24/period-572/bounds.csv">Period-572 bounds</a> · <a href="{BASE}/target.py">Search and construction code</a></p>
<h2 id="five-proofs">Five larger proofs from blank</h2>
<p>Lean verifies the approach from blank, the ordered turns of both blocks and the least period. The single 389-letter example belongs to the length-65 construction, the next three to length 143 and the last to length 283. Each proved clock is a block boundary. Path onset is the earlier computational measurement.</p>
{table(big)}
<p>Across {len(times)} segments the kernel checks {sum(int(r['blocks']) for r in times):,} blocks. At each join it compares the entire grid, the clock and the head. <a href="{BASE}/segments.csv">Segment boundaries</a> · <a href="{BASE}/CarrierSound.lean">Replay proof</a> · <a href="{BASE}/CarrierLift.lean">Propagation</a></p>
<h2 id="first-free">The first free turn</h2>
<p>In the standard orientation, the first 6<i>n</i> − 3 letters of the cyclic rule are forced. For every <i>n</i> ≥ 7, the first visit that can use another letter comes at <strong>268<i>n</i> − 231</strong> completed moves at (−1, −2), facing east. For lengths five and six the clocks are 1,034 and 2,112. A shorter cyclic word may already have fixed that next letter.</p>
<p><a href="{BASE}/FirstLetter.lean">First-read theorems</a> · <a href="{BASE}/endpoints.json">Golly and TurmiteCore endpoints</a></p>
<h2 id="six-proofs">All 15 orders at six occur</h2>
<p><a href="period412.html">Inspect all 15 orders and 116 new blank starts</a>. Every order has a primitive rule at lengths 53, 54 and 55 and at every length from 108 onwards. The builder accepts all of these options.</p>
<h3>The original ten examples</h3>
<p>The first screen yielded {len(six)} fixed words for six orders of period 412. It covered 262,143 primitive candidates through length 50 and a million possible starting clocks per word. Two other words matched for 576 and 2,276 turns before diverging. Even five matching periods can end.</p>
{table(six)}
<p><a href="{BASE}/six.csv">Literal rules and three onset clocks</a> · <a href="{BASE}/screen.csv">Search totals</a> · <a href="{BASE}/matches.csv">Matches of 64 or more turns</a></p>
<h2 id="designs">Four orders at one length</h2>
<p>Each 348-letter rule follows a recorded blank path. Lean proves that <strong>every length from 174 onwards</strong> works for all four orders. The shortest retained prefix uses only 57 letters and is itself primitive. The generated words have new spellings of known orders. The length guarantee can exceed the shortest possible word.</p>
{table(designs)}
<p><a href="{BASE}/designs.csv">Construction records</a> · <a href="{BASE}/AllFour.lean">All four orders from length 174</a> · <a href="{BASE}/Completion.lean">Last-letter proof</a> · <a href="{BASE}/Reachability.lean">Finite criterion and primitive extensions</a> · <a href="{BASE}/audit.txt">Axiom report</a> · <a href="{BASE}/kernel.txt">Supporting kernel replay</a></p>"""
