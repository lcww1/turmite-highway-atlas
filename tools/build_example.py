"""Draw the home-page example from the same convention and trace as the LR record."""
import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
COPIES = 20


def figure():
    with (ROOT / "data/highways.csv").open() as stream:
        row = next(r for r in csv.DictReader(stream) if r["rule"] == "LR")
    t0, start, p, dx, dy = (int(row[k]) for k in ("path_onset", "full_onset", "least_period", "dx", "dy"))
    assert (t0, start, p, dx, dy) == (9976, 9977, 104, 2, -2)
    with (ROOT / "data/traces/LR.csv").open() as stream:
        trace = [tuple(map(int, r.values())) for r in csv.DictReader(stream)]
    x = y = heading = 0
    ones, moves, positions = set(), [], []
    direction = ("v-1", "h1", "v1", "h-1")
    for t in range(t0 + p * COPIES + 1):
        positions.append((x, y))
        read = int((x, y) in ones)
        if start <= t < start + p:
            assert trace[t-start] == (t-start, x, y, heading, read)
        ones.symmetric_difference_update([(x, y)])
        heading = (heading + (1 if read else -1)) % 4
        moves.append(direction[heading])
        x += (0, 1, 0, -1)[heading]
        y += (1, 0, -1, 0)[heading]
    assert positions[t0] == (14, 10)
    assert all(positions[t+p] == (a+dx, b+dy) for t,(a,b) in enumerate(positions[:-p]) if t >= t0)
    assert positions[t0-1+p] != (positions[t0-1][0]+dx, positions[t0-1][1]+dy)
    prelude = "".join(moves[:t0])
    period = "".join(moves[t0:t0+p])
    # The final head is displayed by the page, in screen coordinates.
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 600 384">
<title>Langton’s ant from blank to the first twenty repeats</title>
<defs>
<pattern id="grid" width="12" height="12" patternUnits="userSpaceOnUse"><path d="M0 12V0H12" fill="none" stroke="#d2dfd5" stroke-width=".85"/></pattern>
</defs>
<rect width="600" height="384" fill="#edf3ec"/>
<rect width="600" height="384" fill="url(#grid)"/>
<g transform="translate(216 156) scale(6)" fill="none" stroke-linejoin="round" stroke-linecap="round">
<path d="M0 0{prelude}" stroke="#14555a" stroke-width=".36"/>
<path d="M14 -10{period*COPIES}" stroke="#b3c9bf" stroke-width=".42"/>
</g>
</svg>
''', period


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    backdrop, period = figure()
    path = ROOT / "images/langton-start.svg"
    page = ROOT / "index.html"
    html = page.read_text()
    a = html.index('id="one-repeat" d="') + len('id="one-repeat" d="')
    b = html.index('"', a)
    updated = html[:a] + "M0 0" + period + html[b:]
    if args.check:
        assert path.read_text() == backdrop and html == updated
    else:
        path.write_text(backdrop)
        page.write_text(updated)
    print("LR trace, path onset, displacement and 20 displayed periods checked.")
