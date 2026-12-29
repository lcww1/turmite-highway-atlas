"""Compare maximal cyclic runs of left turns in twenty-two proved highways."""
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
    extended = json.loads((DATA/"single-right/extended/certificates.json").read_text())
    prior = {len(a["rule"]):a["source_review"]["assignments"] for a in extended["blank"]}
    for n in range(7, 29):
        word = "L"*(n-2) + "RL"
        url = "../index.html#" + word
        if n <= 16:
            r = next(row for row in rows if row["rule"] == word)
            trace = DATA / "traces" / (word + ".csv")
        else:
            directory = DATA / "single-right/extended" / str(n)
            _, path, _, full = (directory / "onsets.txt").read_text().split()
            reported = n>=22 or any(int(value)>1 for _,value in prior[n])
            r = dict(prior_status="Reported" if reported else "Apparently novel", path_onset=path, full_onset=full)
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
    buttons = "".join(f'<button type="button" aria-pressed="false">{n}</button>' for n in range(7, 29))
    return f"""<section id="single-right">
<h2>Why the period grows by 56 moves</h2>
<p>Put the only R one place before the end of an otherwise all-L word. For each length from 7 through 28 the blank start reaches this drawing. Each period has <strong>42 right turns</strong>. Between consecutive right turns, every group of four left turns takes the ant around a unit square, back to the same position and heading.</p>
<p><a href="../single-right.html">Compare twelve blank starts with balanced seeds of 478, 534, 590, 646, 702 and 758 moves</a>. Lengths 17 through 28 are separate from the index totals through 16.</p>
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
<p>Remove just those complete square circuits from each cyclic run. All twenty-two paths leave the same 68 turns up to phase, a 34-turn sequence repeated twice. Each extra letter adds 14 complete squares in total. That gives <strong>68 + 4 × (14<i>n</i> − 30) = 56<i>n</i> − 52</strong> moves at length <i>n</i>.</p>
<p>The diagram aligns the runs for comparison. The rule cards retain their physical starting positions and directions. Removing circuits changes cell colours, so the shorter path is a geometric comparison only.</p>
<h2 id="seeded">What the Lean proof establishes</h2>
<p>For every length <i>n</i> ≥ 6 an explicit finite seed gives least period <strong>56<i>n</i> − 52</strong>. For even lengths a different, balanced seed gives <strong>28<i>n</i> − 26</strong>. Each block has 21 right turns. At length 12 the two blank-start blocks both last 310 moves, but their turns differ. The full 620 moves are necessary. The balanced seed repeats after 310.</p>
<p>The theorem guarantees propagation once the entrance conditions hold. For three lengths a blank start provably takes a different route. <a href="../single-right.html#classification">See the exceptions and proof status</a>. The table below lists blank runs only. <a href="https://github.com/lcww1/turmite-highway-atlas/blob/v1.10.0/METHODS.md#finite-seeds-for-the-single-right-family">Proof scope and checks</a></p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Onsets and sources by length"><table><thead><tr><th>Length</th><th>Rule</th><th>Period</th><th>Squares</th><th>Path onset</th><th>Full event</th><th>Rule report</th></tr></thead>
<tbody>{"".join(lines)}</tbody></table></div>
<p>At length 16 the first repeating position comes <strong>187,948,616 moves after ten billion</strong>. The <a href="../index.html#LLLLLLRLLLLLLLRL">doubled eight-letter word</a> also has length 16. It follows the 396-move path and has two right-turn letters, so it sits outside this comparison.</p>
<p>All twenty-two use an earlier drawing. The earlier TurmiteLean survey records the periods and both triples for lengths 22–28. See <a href="../single-right.html#classification">the classification and its limits</a>. <a href="../data/single-right/certificate.json">First ten trace digests and source checks</a> · <a href="https://github.com/lcww1/turmite-highway-atlas/blob/v1.8.0/SOURCES.md#one-right-turn-in-the-rule">First ten credits</a> · <a href="../single-right.html">Lengths 17–28</a></p>
<script type="application/json" id="sr-data">{json.dumps(values, separators=(",", ":"))}</script>
<script src="../single-right.js"></script></section>"""


def equal_blocks(info):
    """Position the right turns using actual events in three 590-move blocks."""
    root = DATA/"single-right/extended"
    bars,rows = [],[]
    for n,source,maximum in [(22,"balanced22",81),(24,"24",89),(26,"26",97)]:
        seed = n==22
        a = info["balanced22"] if seed else info["blank"][n-17]
        start = 0 if seed else a["phase"]
        cycle = turns(a["rule"],root/source/"trace.csv")
        t = (cycle+cycle)[start:start+590]
        assert len(t)==590 and t[0]=="R" and t.count("R")==21
        marks = [i for i,c in enumerate(t) if c=="R"]
        gaps = [len(g) for g in t[1:].split("R")]
        assert max(gaps)==maximum and sum(gaps)==569
        x = marks[gaps.index(maximum)]+1
        label = f"{n} · "+("balanced seed" if seed else "first blank block")
        target = "balanced22" if seed else "n"+source
        lines = "".join(f'<path d="M{i+.5} 2v26" stroke="#134e53" stroke-width="1.25"/>' for i in marks)
        bars.append(f'<p><a href="#{target}">{label}</a> · longest run <strong>{maximum} left turns</strong></p>'
                    f'<svg width="100%" viewBox="0 0 590 30" role="img" aria-label="{label}, 21 right turns, longest left run at moves {x+1} to {x+maximum}">'
                    f'<rect width="590" height="30" fill="#e1eae6"/>'
                    f'<rect x="{x}" width="{maximum}" height="30" fill="#cf642b"/>{lines}</svg>')
        rows.append(gaps)
    table = "".join(f"<tr><td>{i+1}</td><td>{a}</td><td>{b}</td><td>{c}</td></tr>"
                    for i,(a,b,c) in enumerate(zip(*rows)))
    return f"""<section id="three-590"><h2>Three different ways to take 590 moves</h2>
<p>The balanced seed at length 22 repeats after 590 moves. At lengths 24 and 26 the first block from the checked entrance also lasts 590 moves. All three contain 21 right turns and 569 left turns. The longest runs show why their orders differ.</p>
<p>Read each bar from left to right. Each dark tick is a right turn. Orange marks the longest uninterrupted run of left turns.</p>
<div style="max-width:760px">{''.join(bars)}</div>
<details><summary>Left turns after each of the 21 right turns</summary><div class="sr-scroll"><table><thead><tr><th>Right turn</th><th>22 · seed</th><th>24 · blank</th><th>26 · blank</th></tr></thead><tbody>{table}</tbody></table></div></details></section>"""


def extension_body():
    from verify_splits import split_panel
    root = "data/single-right/extended"
    info = json.loads((DATA/"single-right/extended/certificates.json").read_text())
    repo = "https://github.com/lcww1/turmite-highway-atlas/blob/v1.29.0/"
    drawing = "shapes/91bc7006e78512e53b53.html#single-right"
    clocks, splits, plates = [], [], []
    bars = []
    for a in reversed(info["blank"]):
        n = len(a["rule"])
        prefix = f"{root}/{n}"
        p = a["period"]
        drift = f'({a["dx"]:+d}, {a["dy"]:+d})'.replace("-", "−")
        clocks.append(f'<tr><td><a href="#n{n}">{n} · blank</a></td><td>{p:,}</td><td>{drift}</td>'
                      + "".join(f'<td>{a[k]:,}</td>' for k in ("path","pose","full","entry"))+"</tr>")
        left,right = a["blocks"]
        first,second = map(tuple,a["splits"])
        splits.append(f"<tr><td>{n} · blank</td><td>{first}</td><td>{left}</td><td>{second}</td><td>{right}</td><td>{p:,}</td></tr>")
        if n >= 19:
            bars.append((f"{n} · blank",left,right))
        notes = {
            28: "The head moves two cells west and two north during a period. The checked blocks take 846 and 670 moves. The 27-cell seed below repeats after 758 moves.",
            27: "Each period advances two cells west and two north. The triples (2, 23, 4) and (23, 0, 17) give blocks of 686 and 774 moves.",
            26: "The head moves two cells west and two north per period. Its two blocks take 590 and 814 moves. A different finite seed with counts (12, 11, 10) repeats after a single 702-move block.",
            25: "The head moves two cells east and two south per period. The two blocks take 566 and 782 moves. Their triples are (0, 0, 18) and (23, 21, 1).",
            24: "From the checked entrance, the first block takes 590 moves and the next 702. The head travels two cells west and two south. The 27-cell seed below divides those 1,292 moves equally and repeats after just 646.",
            23: "The head travels two cells east and two north. The two blocks take 670 and 566 moves. All three complementary totals are odd, so an integer triple cannot stay fixed after a single block.",
            22: "The two blocks contain 169 and 109 complete square circuits. The head travels two cells west and two south per period. The balanced seed below uses 139 circuits in each block.",
            21: "The initial block has the smallest possible counts, (0, 0, 0). At its start two untouched cells have different colours from the entrance template. After 358 moves the ant reaches (31, 108) facing west and the template matches. The three counts then take their maximum values, (19, 17, 15).",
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
            key = f"balanced{n}" if n>=20 else "balanced"
            seed = info[key]
            q = seed["period"]
            triple = tuple(seed["split"])
            clocks.append(f'<tr><td><a href="#{key}">{n} · seed</a></td><td>{q}</td><td>(+1, +1)</td><td>0</td><td>0</td><td>0</td><td>0</td></tr>')
            splits.append(f"<tr><td>{n} · seed</td><td>{triple}</td><td>{q}</td><td>{triple}</td><td>{q}</td><td>{q}</td></tr>")
            if n>=20:
                bars.append((f"{n} · seed",q,q))
            driver = f"{root}/{key}/Balanced{n}.lean" if n>=20 else f"{root}/18/Check18.lean"
            plates.append(f"""<section id="{key}"><h2>{n} letters with a finite seed · {q} moves</h2>
<a class="shape-plate" href="{root}/{key}/plate.png"><img src="{root}/{key}/plate.png" width="1000" height="470" alt="Balanced seed at length {n}, twelve periods and a single enlarged period"></a>
<p>Use the same word, start at (0, 0) facing west and set these <a href="{root}/{key}/seed.csv">27 nonzero cells</a>. Every other cell starts at zero. With counts {triple} each block advances one cell east and one north in <a href="{root}/{key}/trace.csv">{q} moves</a>. The plate retains the orientation of the mathematical seed. <a href="{driver}">Lean driver</a></p></section>""")
    chart = "".join(f'<div><b>{label}</b><div style="width:{100*(a+b)/max(x+y for _,x,y in bars):.4f}%"><span style="flex:{a}">{a}</span><span style="flex:{b}">{b}</span></div></div>'
                    for label,a,b in bars)
    return f"""<p class="breadcrumb">Research supplement · <a href="{drawing}">Explore all twenty-two lengths</a></p>
<h1>One rule, two periods</h1>
<p>At length 28 the blank-start highway has least period <strong>1,516 moves</strong>. Starting with 27 coloured cells it can repeat in <strong>758 moves</strong>. The two walks cover the same 20-edge drawing up to a lattice symmetry.</p>
<p>Only the penultimate colour turns the ant right. From lengths 7 through 28, twenty-two consecutive blank starts now satisfy <strong>56<i>n</i> − 52</strong>. The last twelve lengths sit outside the <a href="coverage.html">length 1–16 survey</a>.</p>
<h2>Two successive blocks</h2>
<p>Each block contains 21 right turns. The bars show the number of moves in each block, starting at a checked entrance.</p>
<div class="block-lengths">{chart}</div>
<p>The blank walks at lengths 27 and 28 keep the predicted period, with a different division into blocks. <a href="#split-test">Check the split across all 22 lengths</a> or <a href="#three-590">compare three 590-move blocks</a>.</p>
{split_panel()}
<div class="sr-scroll" tabindex="0" role="region" aria-label="Onsets in completed moves"><table><thead><tr><th>Start</th><th>Period</th><th>Drift</th><th>Path</th><th>Heading too</th><th>Full event</th><th>Checked entrance</th></tr></thead>
<tbody>{''.join(clocks)}</tbody></table></div>
<h2>When does the period halve?</h2>
<p>After one block the three adjustable square counts (<i>a</i>, <i>b</i>, <i>c</i>) become (<i>n</i> − 2 − <i>a</i>, <i>n</i> − 4 − <i>b</i>, <i>n</i> − 6 − <i>c</i>). A second block restores them. One block suffices only when all three counts return unchanged.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Two successive blocks"><table><thead><tr><th>Start</th><th>First triple</th><th>Moves</th><th>Next triple</th><th>Moves</th><th>Least period</th></tr></thead>
<tbody>{''.join(splits)}<tr><td><a href="index.html#LLLLLLLLLLRL">12 · blank</a></td><td>(0, 7, 5)</td><td>310</td><td>(10, 1, 1)</td><td>310</td><td>620</td></tr></tbody></table></div>
<p>The two 310-move blocks at length 12 have different turns. Equal duration alone cannot halve the period. <a href="{drawing}">Compare the square circuits in all twenty-two blank runs</a>.</p>
{equal_blocks(info)}
{''.join(plates)}
<h2>Evidence and priority</h2>
<p>The <a href="https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=1572863&amp;fields=1023">length-21 highway</a> appears in the June 2023 assignment map. The blank-start determinations at lengths 17–20 appeared new in the earlier atlas review. The <a href="https://github.com/lcww1/turmite-lean/blob/680978aa1eb5c1302b06b6823dc2336b4a92fb29/docs/single_right_blank_data/entrances.csv">TurmiteLean entrance table</a> predates the atlas releases for lengths 22–28. It supplies both triples, period and drift for each of those rules. The atlas independently establishes the three onset clocks. The <a href="https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=11&amp;fields=1023">drawing was reported in 2019</a>. The live volunteer pages for lengths 21–24 were unavailable on 13 December 2026. For lengths 25 and 26 we also checked the live volunteer pages on 14 December 2026. Both record 133,333,336 iterations with no assigned highway, well before the observed path onsets. The <a href="https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=100663295&amp;fields=1023">length-27</a> and <a href="https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=201326591&amp;fields=1023">length-28</a> volunteer records show 120,000,240 and 120,000,000 iterations, respectively, and no assigned highway. The review also includes archived maps, descriptors, histograms and turn sequences.</p>
<p>Two independent programs replayed each blank trajectory. Lean verifies the propagation and least-period theorems given an entrance. Its executable checker accepted each recorded entrance. The long prefixes in this atlas comparison are computational results.</p>
<p>The <a href="https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/TurmiteLean/Highways/SingleRight/Checked27.lean">length-27 proof</a> already derives the least period from blank. Lengths 28 and 236 are on the draft’s <a href="https://github.com/lcww1/turmite-lean/blob/199f05bdafdbfa1d394fc09fb5afe79b355bbbcd/docs/single_right_finite_data/outstanding.csv">outstanding list</a>. Our checks match all 23 physical traces to the earlier table at the exact published times, including position, heading and the order of the two blocks.</p>
<h2 id="classification">Where does the blank-start formula fail?</h2>
<p><a href="exceptions.html">Compare three exceptional plates and their exact onsets</a> · <a href="exceptions.html#lookup">Look up a length and its proof status</a></p>
<p>All three take the <a href="shapes/a4f247deee76e60d0f99.html#exceptional">24-edge route of the period-332 highway</a>. Each of their two blocks contains 29 right turns. Together the blocks take 20<i>n</i> − 40 square circuits and 92 other moves.</p>
<p>On blank grids the <a href="https://github.com/lcww1/turmite-highway-atlas/tree/main/data/sweep/single-right">independent onset study</a> finds the ordinary period at all 58 lengths from 7 through 64. At 65, 143 and 283, <a href="https://github.com/lcww1/turmite-lean/pull/1">TurmiteLean</a> proves <strong>80<i>n</i> − 68</strong>. For every <i>n</i> ≥ 690 it proves <strong>56<i>n</i> − 52</strong>. The <a href="https://github.com/lcww1/turmite-lean/tree/311e11f12348f532ba13474dce2472d72ba96df5/studies/short-sweep/classification">two subsequent proof lists</a> and <a href="https://github.com/lcww1/turmite-lean/tree/c4ed13bae311e7c92715c306a3c8eda235ba4492/studies/short-sweep/advance/nine">the reduction including 41, 45 and 9</a> left 571 cases. The <a href="sweep-decisions.html#single">five further proofs</a> left 566. The <a href="exceptions.html#scope">next seven proofs and length 39</a> leave 558, including 18 below 65. The first-exception claim remains open in Lean.</p>
<p>At length 52 the incoming colour takes another 4,092 moves to match, more than one 2,860-move period. <a href="data/sweep/single-right/all.csv">Compare all 59 records</a> or <a href="https://github.com/lcww1/turmite-lean/blob/b52e73a11718d31acadf0cab404f02cb7e20aae1/TurmiteLean/Highways/SingleRight/Onset.lean">inspect the general onset theorem</a>.</p>
<p><a href="{root}/certificates.json">Certificates and source review</a> · <a href="{repo}METHODS.md#lengths-27-and-28">Reproduce the checks</a> · <a href="{repo}SOURCES.md#lengths-27-and-28">Prior work</a></p>"""
