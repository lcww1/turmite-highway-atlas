"""Publish a walk-through of the second single-right block and a drawing census."""
from pathlib import Path
import csv
import json

DATA = Path(__file__).resolve().parents[1]/"data/family-24"
LEAN = "https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/TurmiteLean/Highways/SingleRight"


def study():
    with (DATA/"walks.csv").open() as f:
        walks = sorted(csv.DictReader(f),key=lambda r:(int(r["period"]),len(r["rule"]),r["rule"]))
    assert len(walks)==132 and len(set(r["period"] for r in walks))==70
    rows = []
    for w in walks:
        word = w["rule"]
        page = "index" if w["source"]=="shape-members" else w["source"]
        rows.append(f'<tr><td><a href="{page}.html#{word}">{word}</a></td><td>{int(w["period"]):,}</td>'
                    f'<td>{int(w["rights"]):,}</td><td>{w["traversal_id"][:12]}</td></tr>')
    choices = []
    with (DATA/"splits.csv").open() as f:
        for r in csv.DictReader(f):
            i = int(r["c"])
            assert i==len(choices)
            choices.append([int(r["first"]),r["turns"],json.loads((DATA/f"seed{i}.json").read_text())["cells"]])
    return f"""<p class="breadcrumb"><a href="studies.html#geometry">Studies</a> · <a href="shapes/a4f247deee76e60d0f99.html">The 24-edge drawing</a></p>
<h1>Four ways to take 332 steps</h1>
<p>The five-letter word <a href="index.html#LLLRL"><code>LLLRL</code></a> reaches the same two-block mechanism as the <a href="exceptions.html">exceptions at lengths 65, 143 and 283</a>. It is the smallest length admitted by that construction. Each block contains 29 right turns. Together they advance the ant by two cells along each axis.</p>
<p><strong>All four orders occur from blank.</strong> <a href="selection.html">Compare the 22 longer rules</a> and see how three cells identify an order at a certified entrance.</p>
<p><a href="#four">Compare the four seeds</a> · <a href="#entrance">Find the entrance from blank</a> · <a href="#count">Count the orders</a> · <a href="#census">Browse 132 records</a></p>
<h2 id="four">Same edges, different timing</h2>
<p>For this comparison the ant faces east in local coordinates. Its first step is a right turn. Every four consecutive left turns complete a square. Changing the initial colours shifts some of those circuits from one block to the other.</p>
<section class="sr-console" id="lab24" hidden>
<div class="sr-lengths" id="seeds24" aria-label="Moves in the first and second block">{''.join(f'<button type="button" id="order{c}" data-c="{c}">{s[0]} + {332-s[0]}</button>' for c,s in enumerate(choices))}</div>
<div class="f24-panels"><div><h3 id="left-title"></h3><svg id="left24" viewBox="0 0 376 324" role="img" aria-labelledby="left-title"></svg><output id="left-value"></output></div>
<div><h3 id="right-title"></h3><svg id="right24" viewBox="0 0 376 324" role="img" aria-labelledby="right-title"></svg><output id="right-value"></output></div></div>
<p>The two views align the starts of the blocks. Pale lines show the whole block, coloured lines the path so far. Each arrow shows the incoming heading. The readout gives the next turn.</p>
<label for="phase24">Moves completed in each block</label>
<input id="phase24" type="range" min="0" value="71" max="174">
<div class="sr-lengths" id="controls24"><button type="button" id="prev24">−1</button><button type="button" id="next24">+1</button><button type="button" id="diff24">First different turn</button><button type="button" id="end24">Finish both</button></div>
<p id="note24" aria-live="polite"></p><a id="seed24">Download this finite seed</a>
</section>
<script id="choices24" type="application/json">{json.dumps(choices,separators=(',',':'))}</script>
<script defer src="family24.js"></script>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Four splits up to block exchange"><table><thead><tr><th>First counts</th><th>Second counts</th><th>Block lengths</th><th>First different turn</th><th>Seed</th></tr></thead>
<tbody>{''.join(f'<tr><td>(0, 1, {c})</td><td>(0, 0, {3-c})</td><td>{k} + {332-k}</td><td>{next(i+1 for i,(a,b) in enumerate(zip(t[:k],t[k:])) if a!=b)}</td><td><a href="data/family-24/seed{c}.json">JSON</a></td></tr>' for c,(k,t,_) in enumerate(choices))}</tbody></table></div>
<p><strong>Why does 166 + 166 still take 332 moves?</strong> The first 71 turns agree. On turn 72 the first block reads colour 2 and turns left. The second reads 3 and turns right. Their equal durations conceal different routes. A half-period would require the same turn at every phase.</p>
<h2 id="entrance">Where the blank walk joins</h2>
<p>The path starts repeating at move <strong>8,817,703,943</strong>. The incoming heading joins one move later, and the full read sequence settles at 8,817,704,078. Advance another 120 moves to reach the first of three consecutive right turns that open the 158-move block.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Observed block starts"><table><thead><tr><th>Completed moves</th><th>Head (E, N)</th><th>Next block</th><th>Nonzero cells on the rays</th></tr></thead><tbody>
<tr><td>8,817,704,198</td><td>(1083, −1441)</td><td>158</td><td>38</td></tr>
<tr><td>8,817,704,356</td><td>(1084, −1442)</td><td>174</td><td>35</td></tr>
<tr><td>8,817,704,530</td><td>(1085, −1443)</td><td>158</td><td>38</td></tr>
</tbody></table></div>
<p>The head faces south at all three boundaries. The first two blocks translate it by (2, −2). The repeated spellings of length 10 and 15 have the same path and turn order. Their colour counters run to different limits.</p>
<p>Two literal programs checked the blank orbit. A Lean executable checked the recorded entrance, the second block and the translated return on the thirteen forward rays that the theorem uses. Lean also proves the entrance directly from blank. The kernel checks 1,680 parts, the complete grids at every join and the clear region ahead. The theorem starts 120 moves after full-event onset and gives least period 332 with displacement (2, −2). Golly 5.0 and TurmiteCore agreed at 15 endpoints from the projected entrance and four finite seeds.</p>
<p><a href="data/family-24/blank/BlankProof.lean">Blank-start theorem</a> · <a href="data/family-24/blank/kernel.txt">Kernel audit</a> · <a href="data/family-24/blank/README.md">Reproduction</a></p>
<p><a href="data/family-24/snapshot.zip">Full tape at the first entrance</a> · <a href="data/family-24/entrance.json">38-cell projection</a> · <a href="data/family-24/window.csv">Physical window</a> · <a href="data/family-24/CheckFive.lean">Lean checks</a> · <a href="data/family-24/endpoints.json">Endpoint digests</a></p>
<h2 id="count">One drawing for the whole construction</h2>
<p><strong>Lean proves both results for every length from five.</strong> The <a href="data/family-24/Orders.lean">counting proof</a> distinguishes the turn orders of the seeded walks. The <a href="data/family-24/Geometry.lean">geometry proof</a> checks both halves of the two-cell translation before reducing the repeat to one cell. <a href="data/family-24/general-lean.txt">Kernel replay and axioms</a></p>
<p>For length <i>n</i> ≥ 5, choose the first block’s counts (<i>a</i>, <i>b</i>, <i>c</i>). The second block must use (<i>n</i> − 5 − <i>a</i>, <i>n</i> − 4 − <i>b</i>, <i>n</i> − 2 − <i>c</i>). All six counts must be nonnegative. The <a href="{LEAN}/SecondPattern.lean">published block</a> gives a least period of <strong>80<i>n</i> − 68</strong> when entered in this way.</p>
<p>Repeating a square changes the timing but adds no edges. Keep one full lap wherever there is at least one, and keep every leftover step. Only the zero or positive status of the six counts can affect the reduced walk. All <a href="data/family-24/masks.csv">33 possible patterns</a> give the same 24 undirected edges per shortest diagonal repeat.</p>
<p>The number of distinct orders within this construction, up to cyclic phase and mirror, is <strong>(<i>n</i> − 4)(<i>n</i> − 3)(<i>n</i> − 1) / 2</strong>. The opening sequence <code>RRRLRLLR</code> marks exactly two block starts per period. The runs after those turns recover the counts. Swapping the two starts pairs the choices with no fixed point. See the <a href="https://github.com/lcww1/turmite-highway-atlas/blob/v1.35.0/FAMILY24.md">counting argument and finite geometry check</a>.</p>
<p>This counts walks available from suitable finite seeds. At length six there are 15 such orders of period 412, while the blank <a href="index.html#LLLLRL">six-letter rule</a> reaches a different drawing of period 988. The <a href="exceptions.html#scope">classification starting at seven</a> has its own scope.</p>
<h2 id="census">A matching period can hide a different walk</h2>
<p>The illustrated catalogue and eight report sheets contain 132 short words on these edges, with 121 orders and 70 different periods. The <a href="sixteen.html#LLLRRLRLLLLLLRLL">sixteen-letter word LLLRRLRLLLLLLRLL</a> also takes 332 moves. It turns right 86 times. The five-letter walk turns right 58 times. Neither cyclic phase nor reflection can identify them.</p>
<details><summary>Browse the 132 walks in order of period</summary>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Recorded walks on these edges"><table><thead><tr><th>Rule</th><th>Period</th><th>Right turns</th><th>Order ID</th></tr></thead><tbody>{''.join(rows)}</tbody></table></div></details>
<p><a href="data/family-24/walks.csv">Full census and sources</a> · <a href="data/family-24/splits.csv">Four cycles</a> · <a href="tools/verify_family24.py">Reproduction checker</a> · <a href="{LEAN}/SecondHighway.lean">TurmiteLean propagation theorem</a></p>"""
