"""Verify the eight Field Atlas additions. Use --field PATH to compare the pinned originals."""

import argparse
import sweep_followup as followup
import sweep_replication as replication
import sweep_advance as advance
import itertools
from collections import defaultdict
from pathlib import Path

from build_coverage import csv_text, primitive, records
from build_shape_index import digest, document, draw_id
from shape_geometry import DELTAS, edge_pattern, shape_word

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data/sweep"
PIN = "1506f68a20a89278f59c2d172ec7a8661a548bd4"
BASE = f"https://github.com/lcww1/turmite-field-atlas/blob/{PIN}/data/short-sweep/"
LIVE = "https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/"
LONG = {"LLLRLLLLRLL", "LLLLRLLLLLR", "LLRLRRLRLRR"}
TRACE = ["phase", "x", "y", "incoming_heading", "read"]
SQUARES = {
    **replication.SQUARES,
    "LRRRLR": ("120,843,081,688", "½", "two-trillion/squares/PROOF.md"),
    "LRRRRLLR": ("14,997,281,622", "½", "trillion/square/PROOF.md"),
    "LRLLLLLLLLRL": ("17,582,860", "¼", "eight-trillion/twelve/README.md"),
    followup.SIXTEEN: ("124,255,940", "¼", "eight-trillion/sixteen/README.md"),
}


def get_rows(path):
    return list(records(path))


def period(path):
    return [tuple(int(r[k]) for k in TRACE[1:]) for r in records(path)]


def collect(field):
    s = field / "data/short-sweep"
    a = s / "two-trillion/forecast/analysis"
    f = s / "two-trillion/families"
    outputs, certs, clocks = {}, [], []

    def add(w, p, dx, dy, path, pose, full, stop, source, trace):
        assert len(trace) == p and path < pose <= full <= stop
        turns = "".join(w[c] for x, y, h, c in trace)
        pattern = edge_pattern(turns)
        certs.append(
            {
                "rule": w,
                "period": p,
                "dx": dx,
                "dy": dy,
                "path": path,
                "pose": pose,
                "full": full,
                "physical_stop": stop,
                "source": source,
                "edges": len(pattern[2]),
                "shape_id": draw_id(pattern),
                "traversal_id": digest(shape_word(turns)),
            }
        )
        outputs[w + ".csv"] = csv_text(
            TRACE, [dict(zip(TRACE, (i, *v))) for i, v in enumerate(trace)]
        )

    for i, r in enumerate(records(s / "trillion/late/highways.csv"), 2):
        w = r["rule"]
        add(
            w,
            *[
                int(r[k])
                for k in (
                    "period",
                    "east",
                    "north",
                    "path",
                    "pose",
                    "full",
                    "verified_at",
                )
            ],
            f"trillion/late/highways.csv#L{i}",
            period(s / f"trillion/late/{w}.csv"),
        )
        clocks.append(
            {
                "rule": w,
                "moves": r["verified_at"],
                "study": "trillion",
                "outcome": "highway",
            }
        )
    (row,) = (a / "late/LLRRRLRR.row").read_text().splitlines()
    w, *v = row.split(",")
    add(
        w,
        *map(int, v),
        "two-trillion/forecast/analysis/late/LLRRRLRR.row",
        period(a / f"late/{w}.csv"),
    )
    ends = {r["rule"]: r for r in records(a / "tables/endpoint.csv")}
    for r in records(a / "tables/stops.csv"):
        w = r["rule"]
        clocks.append(
            {
                "rule": w,
                "moves": r["stop"],
                "study": "depth",
                "outcome": ends[w]["regime"],
            }
        )
    classes = {r["word"]: r for r in records(f / "derived/classes.csv")}
    for i, r in enumerate(records(f / "data/stops.csv"), 2):
        w = r["word"]
        c = classes[w]
        assert r["t"] == c["clock"]
        clocks.append(
            {"rule": w, "moves": r["t"], "study": c["study"], "outcome": c["status"]}
        )
        if w in LONG:
            p, dx, dy, path, pose, full, t = (
                int(r[k])
                for k in ("period", "east", "north", "path", "pose", "full", "t")
            )
            # The stored family period starts at t. Translate back to the first full event.
            raw = period(f / f"data/period/{w}.csv")
            assert len(raw) == p and r["status"] == "highway"
            trace = []
            for j in range(p):
                n, k = divmod(full + j - t, p)
                x, y, h, colour = raw[k]
                trace.append((x + n * dx, y + n * dy, h, colour))
            add(
                w,
                p,
                dx,
                dy,
                path,
                pose,
                full,
                t,
                f"two-trillion/families/data/stops.csv#L{i}",
                trace,
            )
    assert len(clocks) == len({r["rule"] for r in clocks}) == 271
    outputs["replication.csv"] = replication.collect(s, add)
    assert (DATA/"exit.png").read_bytes() == (s/"replication/reserve/analysis/exit.png").read_bytes()
    for name, table in (("certificates", certs), ("observations", clocks)):
        outputs[name + ".csv"] = csv_text(
            table[0].keys(), sorted(table, key=lambda a: (len(a["rule"]), a["rule"]))
        )
    for w, (_, _, file) in SQUARES.items():
        assert w in (s / file.split("#")[0]).read_text()
    latest = s / "eight-trillion"
    outputs.update(followup.collect(latest))
    image = "route-197076.png"
    assert (latest / "entry/long-period" / image).read_bytes() == (DATA / image).read_bytes()
    return outputs


def check_period(r):
    w = r["rule"]
    p, dx, dy, path, pose, full = map(
        int, (r[k] for k in ("period", "dx", "dy", "path", "pose", "full"))
    )
    rows = get_rows(DATA / (w + ".csv"))
    assert [int(v["phase"]) for v in rows] == list(range(p))
    trace = period(DATA / (w + ".csv"))
    assert dx and dy and primitive(w) == w and path + 1 == pose <= full < pose + p
    x, y, h, c = trace[0]
    points = trace + [(x + dx, y + dy, h, c)]
    turns = ""
    # A late translated cell has no prelude. Earlier reads come from this phase's
    # own period and all phases farther forward on the same displacement ray.
    by_line = defaultdict(list)
    for i, (x, y, h, c) in enumerate(trace):
        by_line[x * dy - y * dx, x % abs(dx)].append((x, i))
    for i, ((x, y, h, c), (u, v, k, _)) in enumerate(itertools.pairwise(points)):
        ray = by_line[x * dy - y * dx, x % abs(dx)]
        earlier = sum((a - x) * dx > 0 or (a == x and j < i) for a, j in ray)
        assert c == earlier % len(w), (w, i, c, earlier)
        turns += w[c]
        assert k == (h + (1 if w[c] == "R" else -1)) % 4
        assert (u, v) == (x + DELTAS[k][0], y + DELTAS[k][1])
    assert primitive(turns) == turns
    assert digest(shape_word(turns)) == r["traversal_id"]
    shape = edge_pattern(turns)
    assert draw_id(shape) == r["shape_id"] and len(shape[2]) == int(r["edges"])
    return points


def picture(w, points):
    xy = [(x - points[0][0], points[0][1] - y) for x, y, _, _ in points]
    x, y = zip(*xy)
    box = f"{min(x) - 1} {min(y) - 1} {max(x) - min(x) + 2} {max(y) - min(y) + 2}"
    coords = " ".join(f"{u},{v}" for u, v in xy)
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="{box}" width="1000" height="470">
<title>{w} · one period north up, beginning at full onset</title>
<polyline points="{coords}" stroke="#21636a" stroke-width=".14" fill="none" stroke-linejoin="round"/>
<circle cx="0" cy="0" r=".28" fill="#fcfbf7" stroke="#172c2e" stroke-width=".12"/>
<circle cx="{x[-1]}" cy="{y[-1]}" r=".27" fill="#bd4826"/></svg>
'''


def build():
    entries = get_rows(DATA / "certificates.csv")
    by_word = {a["rule"]: a for a in entries}
    assert set(by_word) == LONG | {replication.EXIT, "LRLRL", "LRRLR", "LRRLRRRL", "LLRRRLRR"}
    assert by_word["LRLRL"]["shape_id"] == by_word["LLLLRLLLLLR"]["shape_id"]
    assert by_word["LRLRL"]["traversal_id"] != by_word["LLLLRLLLLLR"]["traversal_id"]
    clocks = {r["rule"]: r["moves"] for r in records(DATA / "observations.csv")}
    latest = get_rows(DATA / "replication.csv")
    replication.check(latest)
    clocks.update({a["rule"]:a["moves"] for a in latest})
    files, cards, rows = {}, [], []
    for a in sorted(entries, key=lambda r: -int(r["path"])):
        w = a["rule"]
        assert a["physical_stop"] == clocks[w]
        points = check_period(a)
        files[DATA / (w + ".svg")] = picture(w, points)
        p, dx, dy, path, pose, full = (
            int(a[k]) for k in ("period", "dx", "dy", "path", "pose", "full")
        )
        rows.append(
            f'<tr><th><a href="#{w}">{w}</a></th><td>{p:,}</td><td>({dx:+}, {dy:+})</td><td>{path:,}</td><td>{pose:,}</td><td>{full:,}</td></tr>'
        )
        cards.append(f'''<article id="{w}"><h2>{w} · {p:,} moves</h2>
<a href="data/sweep/{w}.svg"><img alt="One period of {w}" width="1000" height="470" src="data/sweep/{w}.svg"></a>
<p>Path from {path:,} · drift ({dx:+}, {dy:+})<br>Heading from {pose:,} · full event from {full:,}</p>
<p>{a["edges"]} edges per spatial repeat · physical stop {int(a["physical_stop"]):,}</p>
<p><a href="data/sweep/{w}.csv">Trace</a> · <a href="{(replication.BASE if w == replication.EXIT else BASE) + a["source"]}">Source</a> · <a href="coverage.html#{w}">Coverage</a></p></article>''')
    def source(file):
        if file.startswith("replication/"):
            return replication.BASE + file
        if file.startswith("eight-trillion/"):
            return followup.BASE + file.split("/", 1)[1]
        return BASE + file

    squares = "".join(
        f'<li><a href="coverage.html#{w}">{w}</a> · <a href="{source(file)}">Induction from move {t}</a> · limiting area per move {rate}</li>'
        for w, (t, rate, file) in SQUARES.items()
    )
    body = f'''<p class="breadcrumb"><a href="short-proof-index.html">Short highways</a> · <a href="{LIVE}">Field Atlas sweep</a></p>
<h1>The short-rule sweep</h1>
<p><a href="#mechanisms">New results</a> · <a href="#decisions">First predictions</a> · <a href="#advance">Two nine-letter rules</a> · <a href="#seven">Eight later highways</a> · <a href="#multiplicity">Exponentially many orders</a> · <a href="#squares">Expanding squares</a> · <a href="#entry">384 entry trials</a> · <a href="#long-period">197,076 moves</a> · <a href="#family">A family of least periods</a></p>
{advance.intro()}
<h2 id="seven">The 50th short highway</h2>
<p>The position of <a href="#LRRLRLLR">LRRLRLLR</a> starts translating at <strong>3,623,949,267,462</strong> moves. Heading and colour join one move later. Every 1,580 moves the walk shifts eight east and eight south, adding 196 sites. Detection came 3,556,602 moves after the first repeating position.</p>
<p>An independent replay from blank matched the three complete saved grids, including all 1,560,698,534 cells of the detection rectangle. Lean proves continuation from the recorded field. The approach from blank is computational evidence. <a href="{replication.LIVE}#exit">See the escape and the forecast test</a> · <a href="{replication.BASE}replication/exit/README.md">Exact onset and area</a> · <a href="{replication.LEAN}exit">Lean hypotheses</a></p>
<a href="data/sweep/exit.png"><img class="comparison" src="data/sweep/exit.png" alt="A thin highway leaves the compact region to the southeast. The first two complete blocks each move the ant eight cells east and eight south."></a>
<p><a href="{replication.LIVE}#forecast">Compare all 69 walks</a> · <a href="#multiplicity">Explore the infinite family</a> · <a href="exceptions.html#lookup">Look up single-right proof status</a></p>
<h3>Eight later arrivals</h3>
<p>Three short walks settled by one trillion moves. The fourth, <a href="#LLRRRLRR">LLRRRLRR</a>, kept spreading for another half trillion. The fifth came from the 69 held-back phases. The short survey now has 50 verified highways among 236 primitive words. A separate test of starting colours added three eleven-letter highways.</p>
<p>Clocks count completed moves from a blank grid. Path means positions alone. Pose adds the incoming heading. The full event also repeats the colour read. Drift is east, north. A physical stop can fall well after a first repeating position.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Onsets in completed moves"><table><thead><tr><th>Rule</th><th>Period</th><th>Drift</th><th>Path</th><th>Pose</th><th>Full event</th></tr></thead>
<tbody>{"".join(rows)}</tbody></table></div>
<p><a href="data/sweep/certificates.csv">All onsets</a> · <a href="data/sweep/observations.csv">271 earlier stops</a> · <a href="data/sweep/replication.csv">98 later observations</a> · <a href="{LIVE}two-trillion/#depth">Step through the periods</a></p>
<h2>Same drawing, different order</h2>
<p>The 252 moves of <a href="#LRLRL">LRLRL</a> and the 396 moves of <a href="#LLLLRLLLLLR">LLLLRLLLLLR</a> trace the same 24 undirected edges per spatial repeat. Their turns differ even after reflection and a change of starting phase. For the 272-move route, <a href="{LIVE}two-trillion/#families">3,676 compatible volunteer assignments</a> reproduced the same order. Those cases were selected by archive labels.</p>
<p>Each drawing shows one period at full onset, north up. The open circle marks the start and the orange dot marks the finish. The trace files retain absolute lattice coordinates.</p>
<div class="drawing-grid">{"".join(cards)}</div>
<h2 id="squares">Seven expanding squares</h2><p>Quadratic area growth in the block number and linear growth in box width give a square of positive limiting fill. A translating path would stay in a strip of bounded width and could visit only linearly many cells in those boxes. The listed entrances suffice for the recurrence. The six- and eight-letter results combine checked traces and written inductions. Lean proves the twelve- and sixteen-letter results from blank. The three new gap-four inductions below use the later entrances of the written constructions. Lean also proves the two words starting LLL from earlier entrances at moves 3,232 and 13,302. The reflected word starting LRRR uses a separate written argument. <a href="{replication.LIVE}#growth">Gap-four results</a> · <a href="{replication.LEAN}squares">Two new Lean proofs</a></p>
<ul>{squares}</ul>
<p>After 100 million moves, <a href="coverage.html#LRLLLLLLLLLLLLRL">LRLLLLLLLLLLLLRL</a> had visited just 1,276 sites. Its last return to the origin comes at move 124,245,760. At move 124,255,940 it reaches height 32 with 3,884 sites, enough to certify perpetual expansion. This settles one previously open coverage record.</p>
<p><a href="{followup.PROOFS}sixteen">16-letter Lean proof</a> · <a href="{followup.PROOFS}twelve">12-letter Lean proof</a> · <a href="{followup.LIVE}#squares">Compare three starting colours</a> · <a href="{followup.PROOFS}cubic">The cubic entrance law</a></p>
<h3>What happened to the compact walks?</h3>
<p>One walk per cycle continued from two to eight trillion moves. <a href="{followup.LIVE}#depth-lab">All 22 stayed compact</a> through both doublings. Of <a href="{replication.LIVE}#ledger">the other 69</a>, 67 finished compact, one reached the site limit and one became the 50th short highway. Among the 67 survivors the pooled area forecast beat the fixed ⅔ prediction by 0.0682 percentage points, reversing the earlier result. The <a href="{followup.LIVE}#census">115-phase census</a> distinguishes slow growth from permanent confinement. Read the <a href="data/sweep/follow-up.csv">observations and square checkpoints</a> alongside the earlier records.</p>
{replication.entry()}
{followup.section(DATA)}
<p><a href="{LIVE}two-trillion/#square">Compare the four square plans</a> · <a href="{LIVE}two-trillion/#entry">Can a near match predict entry?</a> · <a href="https://github.com/lcww1/turmite-highway-atlas/tree/main/data/sweep">Reproduction guide</a></p>'''
    files[ROOT / "sweep.html"] = document(
        "The short-rule sweep",
        "Studies",
        body,
    )
    return files


def apply(outputs, write):
    for path, content in outputs.items():
        if write:
            path.write_text(content)
        else:
            assert path.read_bytes() == content.encode(), path


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--field", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.field:
        apply({DATA / k: v for k, v in collect(args.field).items()}, args.write)
    apply(build(), args.write)
    if not args.write:
        ledger = {r["rule"]: r for r in records(ROOT / "data/coverage/rules.csv")}
        for i, a in enumerate(records(DATA / "certificates.csv"), 2):
            w = a["rule"]
            for n in range(1, 16 // len(w) + 1):
                r = ledger[w * n]
                assert r["proof_basis"] == w and r["status"] == (
                    "atlas" if n==1 and w in {"LLRRRLRR","LRRLRRRL","LLLRLLLLRLL"} else "replay" if n==1 else "repetition"
                )
                assert all(r[k] == a[k] for k in ("period", "dx", "dy"))
                if n == 1:
                    assert r["replay_ref"] == f"sweep/certificates.csv:{i}"
        for w in SQUARES:
            for n in range(1, 16 // len(w) + 1):
                r = ledger[w * n]
                assert r["status"] == "excluded" and r["proof_basis"] == w
                assert r["exclusion"] == "expanding square (strip induction)"
        checkpoints = get_rows(DATA / "follow-up.csv") + get_rows(DATA / "replication.csv")
        assert all(r["rule"] in ledger for r in checkpoints)
        for r in checkpoints:
            if r["study"] == "squares":
                assert ledger[r["rule"]]["status"] == "excluded"
            if r["outcome"] == "highway":
                assert ledger[r["rule"]]["period"]
    print(
        "Eight full periods, translated read counts, geometry and illustrations checked."
    )
