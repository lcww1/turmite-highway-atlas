"""Build a common strip four cells long on each axis for the 40-edge drawing."""
import csv
import gzip
from collections import Counter
from html import escape
from pathlib import Path

from long_traversals import turns
from shape_geometry import edge_pattern, shape_word, vertices
from verify_shapes import literal_transforms, read_rows

DATA = Path(__file__).resolve().parents[1] / "data"
SHORT, LONG = "LLRLRLR", "LLLLLLLLLLRLRLLR"
COLOURS = ("#83aca9", "#20656a", "#ca582b", "#832648")
LABELS = ("1–3", "4–7", "8–15", "16+")


def crossings(cycle, support):
    # Use one 4-by-4 translation cell. Do not assume that the count on an
    # edge agrees with the count two cells farther on in the 880-step walk.
    for path in literal_transforms(vertices(cycle)):
        dx, dy = path[-1]
        if dx != dy or abs(dx) not in (2, 4):
            continue
        count = Counter()
        for start, end in zip(path, path[1:]):
            x, y = min(start, end)
            for offset in range(0, 4, abs(dx)):
                count[y-x, (y+offset) % 4, start[1] == end[1]] += 1
        low = min(u for u, _, _ in count)
        for shift in range(4):
            aligned = {(u-low, (v+shift) % 4, h): n for (u, v, h), n in count.items()}
            if set(aligned) == support:
                assert sum(aligned.values()) == len(cycle) * (4 // abs(dx))
                return aligned
    raise ValueError("The repeating unit edges do not align")


def chart(counts, label):
    lines = []
    for (u, v, horizontal), n in counts.items():
        # Select representatives by a transverse cut, then show three copies.
        for j in range(3):
            y = v - 4 * ((2*v - u) // 8) + 4*j
            x = y - u
            lines.append((x, y, x + int(horizontal), y + int(not horizontal), n))
    x0, y0 = min(l[0] for l in lines), min(l[1] for l in lines)
    x1, y1 = max(l[2] for l in lines), max(l[3] for l in lines)
    width, height = 12*(x1-x0+2), 12*(y1-y0+2)
    out = [f'<svg viewBox="0 0 {width} {height}" role="img" aria-label="{escape(label)}" '
           'stroke-linecap="round" fill="none">']
    paths = [[] for _ in COLOURS]
    for x, y, a, b, n in sorted(lines):
        bucket = sum(n >= bound for bound in (4, 8, 16))
        paths[bucket].append(f'M{12*(x-x0+1)} {12*(y1-y+1)}l{12*(a-x)} {12*(y-b)}')
    for i, commands in enumerate(paths):
        if commands:
            out.append(f'<path stroke="{COLOURS[i]}" stroke-width="{1.5+i*.55}" d="{"".join(commands)}"/>')
    return "".join(out) + "</svg>"


def comparison():
    a, b = [turns(word, DATA / "traces" / (word + ".csv")) for word in (SHORT, LONG)]
    major, minor, edges = edge_pattern(a)
    assert (major, minor, len(edges)) == (2, 2, 40)
    support = {(u, v+offset, h) for u, v, h in edges for offset in (0, 2)}
    with gzip.open(DATA / "shape-review/volunteer-replays.csv.gz", "rt") as f:
        rows = list(csv.DictReader(f))
    examples = {}
    for r in read_rows(DATA / "period-196/earlier.csv"):
        if r["period"] == "324":
            sample = rows[int(r["line"])-2]
            assert sample["number"] == r["number"]
            u = sample["turns"]
            examples.setdefault(shape_word(u), []).append((r, u))
    assert len(examples) == 8
    c, d = (next(u for u, group in examples.items() if any(r["number"] == n for r, _ in group))
            for n in ("202307648", "384894911"))
    assert crossings(examples[c][0][1], support) == crossings(examples[d][0][1], support)
    mismatch = [i for i, (x, y) in enumerate(zip(c, d)) if x != y]
    assert len(mismatch) == 42 and mismatch[0] == 194

    def excerpt(number, seq):
        letters = "".join(f"<mark>{seq[i]}</mark>" if i in mismatch else seq[i] for i in range(188, 208))
        return f'<div><span>Example {number}</span><code>{letters}</code></div>'

    def panel(title, cycle, text):
        counts = crossings(cycle, support)
        return (f'<article><h3>{title} moves</h3>' + chart(counts, f'{title} moves per period, three aligned strips')
                + f'<p><strong>{sum(counts.values())} crossings</strong> per 80 edges</p>{text}</article>')

    out = ['<section id="comparison"><h2>One drawing, ten orders of travel</h2>',
           '<p>The same 40 edges repeat every two cells along each axis. To compare equal distances, '
           'count crossings in a strip of 80 edges. The 196- and 324-move walks take two periods to cover it. '
           'The 880-move walk takes one. Each diagram shows three copies of that strip, aligned by grid symmetry.</p>',
           '<div class="edge-key">Passes per edge ' + "".join(
               f'<span><i style="background:{c}"></i>{label}</span>' for c, label in zip(COLOURS, LABELS)) + '</div>',
           '<div class="drawing-grid edge-panels">',
           panel(196, a, '<p><a href="../index.html#LLRLRLR">Seven letters</a> · '
                 '<a href="../index.html#LLRLRLRLLRLRLR">Fourteen letters</a></p>'),
           '<div><label for="order324">324-move example</label><select id="order324">']
    for i, group in enumerate(examples.values(), 1):
        n = int(group[0][0]["number"])
        out.append(f'<option value="{i}">{i} of 8 · Rule {n:,}</option>')
    out.append('</select>')
    for i, group in enumerate(examples.values(), 1):
        links = " · ".join(f'<a href="{escape(r["url"])}">{escape(r["author"])} {int(r["number"]):,}</a>'
                           for r, _ in group)
        out.append(f'<div data-order="{i}"' + ('' if i == 1 else ' hidden') + '>'
                   + panel(324, group[0][1], f'<p>{links}</p>') + '</div>')
    out.extend(['</div>', panel(880, b, f'<p><a href="../index.html#{LONG}">Sixteen letters</a></p>'),
                '</div><p>Ten longer volunteer rules supply eight different 324-turn cycles, counting changes '
                'of starting phase and reflection as equivalent. '
                'The first departures at a fresh cell rule out all eight cycles for words through length 16.</p>',
                '<p><strong>Try examples 3 and 6.</strong> They have identical counts on all 80 edges. '
                'Their turn sequences differ at 42 positions when each starts at its alphabetically first rotation '
                'across both reflections. The first difference is at turn 195.</p>',
                '<div class="turn-pair"><strong>Turns 189–208</strong> · Differences highlighted'
                + excerpt(3, c) + excerpt(6, d) + '</div>',
                '<p>MrCamoga recorded the 880-move rule in July 2019. Two further records from 2020, '
                '<a href="https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=316843&amp;fields=1023">316,843</a> and '
                '<a href="https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=469588&amp;fields=1023">469,588</a>, '
                'reproduce the 196-turn cycle. Tim McNamara reported the seven-letter mirror and its exact path onset. '
                'The two atlas spellings start repeating their path at move 1,880,688,044 and their full events one move later. '
                'Their positions and headings agree throughout. Their read states differ on 62 of 196 departures.</p>',
                '<p><a href="../data/period-196/earlier.csv">324- and 880-move sources</a> · '
                '<a href="../data/period-196/certificate.json">Proofs and 196-move comparisons</a></p>',
                '<script>const chooser = document.getElementById("order324");'
                'function showOrder(){document.querySelectorAll("[data-order]").forEach('
                'item => item.hidden = item.dataset.order !== chooser.value);}'
                'chooser.addEventListener("change", showOrder); showOrder();</script></section>'])
    return "\n".join(out)
