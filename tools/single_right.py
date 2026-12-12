"""Compare maximal cyclic runs of left turns in twelve proved highways."""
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
    for n in range(7, 19):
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
    buttons = "".join(f'<button type="button" aria-pressed="false">{n}</button>' for n in range(7, 19))
    return f"""<section id="single-right">
<h2>Why the period grows by 56 moves</h2>
<p>Put the only R one place before the end of an otherwise all-L word. For each length from 7 through 18 the blank start reaches this drawing. Each period has <strong>42 right turns</strong>. Between consecutive right turns, every group of four left turns takes the ant around a unit square, back to the same position and heading.</p>
<p><a href="../single-right.html">Compare 900 and 956 moves from blank with the balanced 478-move seed</a>. Lengths 17 and 18 are separate from the index totals through 16.</p>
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
<p>Remove just those complete square circuits from each cyclic run. All twelve paths leave the same 68 turns up to phase, a 34-turn sequence repeated twice. Each extra letter adds 14 complete squares in total. That gives <strong>68 + 4 × (14<i>n</i> − 30) = 56<i>n</i> − 52</strong> moves at length <i>n</i>.</p>
<p>The diagram aligns the runs for comparison. The rule cards retain their physical starting positions and directions. Removing circuits changes cell colours, so the shorter path is a geometric comparison only.</p>
<h2 id="seeded">What the Lean proof establishes</h2>
<p>For every length <i>n</i> ≥ 6 an explicit finite seed gives least period <strong>56<i>n</i> − 52</strong>. For even lengths a different, balanced seed gives <strong>28<i>n</i> − 26</strong>. Each block has 21 right turns. At length 12 the two blank-start blocks both last 310 moves, but their turns differ. The full 620 moves are necessary. The balanced seed repeats after 310.</p>
<p>The theorem guarantees propagation once the entrance conditions hold. Whether every blank start from length 7 reaches such an entrance remains open. The table below lists blank runs only. <a href="https://github.com/lcww1/turmite-highway-atlas/blob/v1.10.0/METHODS.md#finite-seeds-for-the-single-right-family">Proof scope and checks</a></p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Onsets and sources by length"><table><thead><tr><th>Length</th><th>Rule</th><th>Period</th><th>Squares</th><th>Path onset</th><th>Full event</th><th>Rule report</th></tr></thead>
<tbody>{"".join(lines)}</tbody></table></div>
<p>At length 16 the first repeating position comes <strong>187,948,616 moves after ten billion</strong>. The <a href="../index.html#LLLLLLRLLLLLLLRL">doubled eight-letter word</a> also has length 16. It follows the 396-move path and has two right-turn letters, so it sits outside this comparison.</p>
<p>All twelve use an earlier drawing. The six apparently novel determinations also have apparently new turn cycles in the sources reviewed. <a href="../data/single-right/certificate.json">First ten trace digests and source checks</a> · <a href="https://github.com/lcww1/turmite-highway-atlas/blob/v1.8.0/SOURCES.md#one-right-turn-in-the-rule">Rule and traversal credits</a></p>
<script type="application/json" id="sr-data">{json.dumps(values, separators=(",", ":"))}</script>
<script src="../single-right.js"></script></section>"""
