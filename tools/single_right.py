"""Compare maximal cyclic runs of left turns in fourteen proved highways."""
import json
from pathlib import Path

from long_traversals import turns

DATA = Path(__file__).resolve().parents[1] / "data"


def gaps(cycle):
    # Each gap starts with R. Align the 42 remainders across lengths, then
    # break the twofold tie by the run lengths. No physical trace is changed.
    i = cycle.index("R")
    runs = [len(block) for block in (cycle[i:] + cycle[:i])[1:].split("R")]
    return min((runs[j:]+runs[:j] for j in range(len(runs))),
               key=lambda row: ([v % 4 for v in row], row))


def panel(rows):
    values = []
    lines = []
    for n in range(7, 21):
        word = "L"*(n-2) + "RL"
        url = "../index.html#" + word
        if n <= 16:
            r = next(row for row in rows if row["rule"] == word)
            trace = DATA / "traces" / (word + ".csv")
        else:
            directory = DATA / "single-right/extended" / str(n)
            _, path, _, full = (directory / "onsets.txt").read_text().split()
            r = dict(prior_status="Apparently novel", path_onset=path, full_onset=full)
            trace = directory / "trace.csv"
            url = f"../single-right.html#n{n}"
        sequence = turns(word, trace)
        runs = gaps(sequence)
        squares = sum(m//4 for m in runs)
        assert len(runs) == 42 and squares == 14*n-30 and len(sequence) == 68+4*squares
        values.append(dict(word=word, runs=runs, period=len(sequence)))
        label = "Apparently novel" if r["prior_status"] == "Apparently novel" else "Reported"
        lines.append(f'<tr data-length="{n}"><td>{n}</td><td><a href="{url}">{word}</a></td>'
                     f'<td>{len(sequence)}</td><td>{squares}</td><td>{int(r["path_onset"]):,}</td>'
                     f'<td>{int(r["full_onset"]):,}</td><td>{label}</td></tr>')
    assert len({tuple(m % 4 for m in v["runs"]) for v in values}) == 1
    buttons = "".join(f'<button type="button" aria-pressed="false">{n}</button>' for n in range(7, 21))
    return f"""<section id="single-right">
<h2>Why the period grows by 56 moves</h2>
<p>Put the only R one place before the end of an otherwise all-L word. For each length from 7 through 20 the blank start reaches this drawing. Each period has <strong>42 right turns</strong>. Between consecutive right turns, every group of four left turns takes the ant around a unit square, back to the same position and heading.</p>
<p><a href="../single-right.html">Compare four blank starts with the balanced 478- and 534-move seeds</a>. Lengths 17 through 20 are separate from the index totals through 16.</p>
<div class="sr-console" hidden>
<div class="sr-lengths" role="group" aria-label="Rule length"><b>Length</b>{buttons}</div>
<div class="sr-body"><div class="sr-figure">
<svg viewBox="0 0 320 260" role="img" aria-label="Aligned path for one period with the selected right turn and its following left turns"></svg>
<p><span>Remaining path</span> · <strong>Selected moves</strong></p></div>
<div class="sr-readout">
<a id="sr-word"></a>
<p class="sr-formula" aria-live="polite"></p>
<p>Complete squares after each right turn</p>
<div class="sr-bars" aria-hidden="true"></div>
<input aria-label="Right turn in the aligned period" type="range" min="1" max="42" step="1">
<p class="sr-step" aria-live="polite"></p>
</div></div></div>
<p>Remove just those complete square circuits from each cyclic run. All fourteen paths leave the same 68 turns up to phase, a 34-turn sequence repeated twice. Each extra letter adds 14 complete squares in total. That gives <strong>68 + 4 × (14<i>n</i> − 30) = 56<i>n</i> − 52</strong> moves at length <i>n</i>.</p>
<p>The diagram aligns the runs for comparison. The rule cards retain their physical starting positions and directions. Removing circuits changes cell colours, so the shorter path is a geometric comparison only.</p>
<h2 id="seeded">What the Lean proof establishes</h2>
<p>For every length <i>n</i> ≥ 6 an explicit finite seed gives least period <strong>56<i>n</i> − 52</strong>. For even lengths a different, balanced seed gives <strong>28<i>n</i> − 26</strong>. Each block has 21 right turns. At length 12 the two blank-start blocks both last 310 moves, but their turns differ. The full 620 moves are necessary. The balanced seed repeats after 310.</p>
<p>The theorem guarantees propagation once the entrance conditions hold. Whether every blank start from length 7 reaches such an entrance remains open. The table below lists blank runs only. <a href="https://github.com/lcww1/turmite-highway-atlas/blob/v1.10.0/METHODS.md#finite-seeds-for-the-single-right-family">Proof scope and checks</a></p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Onsets and sources by length"><table><thead><tr><th>Length</th><th>Rule</th><th>Period</th><th>Squares</th><th>Path onset</th><th>Full event</th><th>Rule report</th></tr></thead>
<tbody>{"".join(lines)}</tbody></table></div>
<p>At length 16 the first repeating position comes <strong>187,948,616 moves after ten billion</strong>. The <a href="../index.html#LLLLLLRLLLLLLLRL">doubled eight-letter word</a> also has length 16. It follows the 396-move path and has two right-turn letters, so it sits outside this comparison.</p>
<p>All fourteen use an earlier drawing. The eight apparently novel determinations also have apparently new turn cycles in the sources reviewed. <a href="../data/single-right/certificate.json">First ten trace digests and source checks</a> · <a href="https://github.com/lcww1/turmite-highway-atlas/blob/v1.8.0/SOURCES.md#one-right-turn-in-the-rule">First ten credits</a> · <a href="../single-right.html">Lengths 17–20</a></p>
<script type="application/json" id="sr-data">{json.dumps(values, separators=(",", ":"))}</script>
<script src="../single-right.js"></script></section>"""


def extension_body():
    root = "data/single-right/extended"
    info = json.loads((DATA/"single-right/extended/certificates.json").read_text())
    repo = "https://github.com/lcww1/turmite-highway-atlas/blob/v1.17.0/"
    drawing = "shapes/91bc7006e78512e53b53.html#single-right"
    clocks, splits, plates = [], [], []
    bars = []
    for a in reversed(info["blank"]):
        n = len(a["rule"])
        prefix = f"{root}/{n}"
        p = a["period"]
        clocks.append(f'<tr><td><a href="#n{n}">{n} · blank</a></td><td>{p:,}</td><td>(−2, +2)</td>'
                      + "".join(f'<td>{a[k]:,}</td>' for k in ("path","pose","full","entry"))+"</tr>")
        left,right = a["blocks"]
        first,second = map(tuple,a["splits"])
        splits.append(f"<tr><td>{n} · blank</td><td>{first}</td><td>{left}</td><td>{second}</td><td>{right}</td><td>{p:,}</td></tr>")
        if n in (19,20):
            bars.append((f"{n} · blank",left,right))
        notes = {
            20: "The head reaches the checked entrance at (−18, 844) facing south. The first block has 171 complete square circuits and the next has 79. The same rule has a balanced seed with 125 circuits per block.",
            19: "The head reaches the checked entrance at (−267, 1,183) facing south. The two blocks have 103 and 133 complete square circuits. Odd lengths cannot balance all three counts.",
            18: "At the first full event the sufficient entrance test fails at just one cell, (242, 921). Its colour is 15 where the template specifies 11. The ant skips that corner because the corresponding square count is zero. Leaving it untouched, the next block begins at (241, 921) facing south and passes the test.",
            17: "At the checked entrance the head is at (−240, 948) facing south. Each pair of blocks adds 208 complete square circuits to the 68 remaining moves."
        }
        plates.append(f"""<section id="n{n}"><h2>{n} letters from blank · {p:,} moves</h2>
<p><code>{a['rule']}</code></p>
<a class="shape-plate" href="{prefix}/plate.png"><img src="{prefix}/plate.png" width="1000" height="470" alt="Blank-start highway at length {n}, twelve periods and a single enlarged period"></a>
<p>The path repeats from <strong>{a['path']:,}</strong> moves. The full event follows {a['full']-a['path']} moves later. {notes[n]}</p>
<p>The entrance checker accepts the state at <strong>{a['entry']:,}</strong> moves, phase {a['phase']} of the full-event cycle. The complete support contains {a['nonzero_at_entry']:,} nonzero cells.</p>
<p><a href="{prefix}/trace.csv">Physical period</a> · <a href="{prefix}/window.csv">Onset window</a> · <a href="{prefix}/snapshot.zip">Full snapshot</a> · <a href="{prefix}/frame.txt">Bounds</a> · <a href="{prefix}/Check{n}.lean">Lean driver</a> · <a href="{prefix}/check.txt">Result</a></p></section>""")
        if n%2==0:
            key = "balanced20" if n==20 else "balanced"
            seed = info[key]
            q = seed["period"]
            triple = tuple(seed["split"])
            clocks.append(f'<tr><td><a href="#{key}">{n} · seed</a></td><td>{q}</td><td>(+1, +1)</td><td>0</td><td>0</td><td>0</td><td>0</td></tr>')
            splits.append(f"<tr><td>{n} · seed</td><td>{triple}</td><td>{q}</td><td>{triple}</td><td>{q}</td><td>{q}</td></tr>")
            if n==20:
                bars.append(("20 · seed",q,q))
            driver = f"{root}/balanced20/Balanced20.lean" if n==20 else f"{root}/18/Check18.lean"
            plates.append(f"""<section id="{key}"><h2>{n} letters with a finite seed · {q} moves</h2>
<a class="shape-plate" href="{root}/{key}/plate.png"><img src="{root}/{key}/plate.png" width="1000" height="470" alt="Balanced seed at length {n}, twelve periods and a single enlarged period"></a>
<p>Use the same word, start at (0, 0) facing west and set these <a href="{root}/{key}/seed.csv">27 nonzero cells</a>. Every other cell starts at zero. With counts {triple} each block advances one cell east and one north in <a href="{root}/{key}/trace.csv">{q} moves</a>. The plate retains the orientation of the mathematical seed. <a href="{driver}">Lean driver</a></p></section>""")
    chart = "".join(f'<div><b>{label}</b><div style="width:{(a+b)/10.68:.4f}%"><span style="flex:{a}">{a}</span><span style="flex:{b}">{b}</span></div></div>'
                    for label,a,b in bars)
    return f"""<p class="breadcrumb">Research supplement · <a href="{drawing}">Explore all fourteen lengths</a></p>
<h1>One rule, two periods</h1>
<p>At length 20 the ant takes <strong>1,068 moves</strong> to repeat its path from blank. Starting with 27 coloured cells it can repeat in <strong>534</strong>. The two walks cover the same 20-edge drawing up to a lattice symmetry.</p>
<p>Only the penultimate colour turns the ant right. From lengths 7 through 20, fourteen consecutive blank starts now satisfy <strong>56<i>n</i> − 52</strong>. The last four lengths sit outside the <a href="coverage.html">length 1–16 survey</a>.</p>
<h2>Two successive blocks</h2>
<p>Each block contains 21 right turns. The bars show the number of moves in each block, starting at a checked entrance.</p>
<div class="block-lengths">{chart}</div>
<p>At length 20 a block can last from 342 to 726 moves. The blank walk comes within eight moves of both extremes. The balanced seed repeats the same block twice. One block is already a full period.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Onsets in completed moves"><table><thead><tr><th>Start</th><th>Period</th><th>Drift</th><th>Path</th><th>Heading too</th><th>Full event</th><th>Checked entrance</th></tr></thead>
<tbody>{''.join(clocks)}</tbody></table></div>
<h2>When does the period halve?</h2>
<p>After one block the three adjustable square counts (<i>a</i>, <i>b</i>, <i>c</i>) become (<i>n</i> − 2 − <i>a</i>, <i>n</i> − 4 − <i>b</i>, <i>n</i> − 6 − <i>c</i>). A second block restores them. One block suffices only when all three counts return unchanged.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Two successive blocks"><table><thead><tr><th>Start</th><th>First triple</th><th>Moves</th><th>Next triple</th><th>Moves</th><th>Least period</th></tr></thead>
<tbody>{''.join(splits)}<tr><td><a href="index.html#LLLLLLLLLLRL">12 · blank</a></td><td>(0, 7, 5)</td><td>310</td><td>(10, 1, 1)</td><td>310</td><td>620</td></tr></tbody></table></div>
<p>The two 310-move blocks at length 12 have different turns. Equal duration alone cannot halve the period. <a href="{drawing}">Compare the square circuits in all fourteen blank runs</a>.</p>
{''.join(plates)}
<h2>Evidence and priority</h2>
<p>The four blank-start determinations at lengths 17–20 and their ordered traversals appear new in the sources reviewed. The <a href="https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11&amp;fields=1023">drawing was reported in 2019</a>. The live volunteer pages for the two newest lengths were unavailable on 13 December 2026. The review used archived maps, descriptors, histograms and turn sequences.</p>
<p>Two independent programs replayed each blank trajectory. Lean verifies the propagation and least-period theorems given an entrance. Its executable checker accepted each recorded entrance. The long prefixes are computational results. Universal reachability from blank remains open.</p>
<p><a href="{root}/certificates.json">Certificates and source review</a> · <a href="{repo}METHODS.md#lengths-19-and-20">Reproduce the checks</a> · <a href="{repo}SOURCES.md#lengths-19-and-20">Prior work</a></p>"""
