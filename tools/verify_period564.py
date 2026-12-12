"""Verify the two blank starts, window comparisons and numbered period-564 survey."""
import argparse
import csv
import gzip
import hashlib
import json
import subprocess
from collections import Counter
from pathlib import Path

from build_shape_index import digest, draw_id
from scan_shape_sources import requirements, volunteer_word
from shape_geometry import DELTAS, MIRROR, edge_pattern, primitive, shape_word
from verify import read_trace
from verify_period196 import check_events, check_start
from verify_period332 import sha
from verify_shapes import common_strip_match, read_rows
from verify_short_rules import verify_endpoint

DATA = Path(__file__).resolve().parents[1] / "data"
DIR = DATA / "period-564"
WORD = "LRRRLRRL"
P = 564


def walk(turns):
    # Use the orientation and phase origin of the eight-letter physical trace.
    x, y, h = 591, 1636, 3
    pts = [(x, y)]
    for turn in turns:
        h = (h + (1 if turn == "R" else -1)) % 4
        dx, dy = DELTAS[h]
        x += dx
        y += dy
        pts.append((x, y))
    return pts


def segments(t, size):
    # Two starts differ by a multiple of (-4,4) iff x+y and x mod 4 agree.
    pts = walk(t + t)
    directions = ["NESW"[DELTAS.index((c-a, d-b))] for (a, b), (c, d) in zip(pts, pts[1:])]
    return [(x+y, x % 4, "".join(directions[i:i+size])) for i, (x, y) in enumerate(pts[:P])]


def compare(a, b):
    left, right = walk(a), walk(b)
    assert left[-1] == right[-1] == (587, 1640)
    assert left[:150] == right[:150] and left[150] != right[150]
    assert sum(x != y for x, y in zip(a, b)) == 74
    for size, kinds in [(1, 160), (2, 282), (3, 412)]:
        x, y = segments(a, size), segments(b, size)
        u, v = Counter(x), Counter(y)
        assert len(u) == len(v) == kinds
        if size < 3:
            assert u == v
        else:
            assert len(u.keys() ^ v.keys()) == 4
            assert sum(u[k] != v[k] for k in u.keys() | v.keys()) == 16
            assert x[148] == (2227, 3, "SWN") and y[148] == (2227, 3, "SEN")
            assert v[y[148]] == 1 and u[y[148]] == 0
    assert left[148] == right[148] == (587, 1640)
    assert left[282] == (590, 1639)
    edges = []
    for p, q in zip(left, left[1:]):
        x, y = min(p, q)
        edges.append((x+y, x % 2, p[1] == q[1]))
    assert len(set(edges[:282])) == len(set(edges[282:])) == len(set(edges)) == 80
    assert Counter(len(set((edges*2)[j:j+282])) for j in range(P)) == {80: 526, 79: 34, 78: 4}


def forward_checks(cert, exe):
    crop = json.loads((DIR / "neighbourhood.json").read_text())
    if exe:
        assert json.loads(subprocess.check_output([exe.resolve()])) == crop
    g = cert["golly"]
    assert g["rule"] == WORD and g["version"] == "5.0"
    verify_endpoint(WORD, g["from_blank"])
    x, y, h, ant = crop["head"]
    cx, cy, start = x, y, crop["step"]
    assert start == 9528886229 and ant == 1 and crop["radius"] == 32
    tape = {(a, b): c for a, b, c in crop["cells"]}
    assert len(tape) == len(crop["cells"]) and all(0 < c < 16 for c in tape.values())

    def state(step):
        cells = sorted(([a, b, c % 8] for (a, b), c in tape.items() if c % 8), key=lambda r: (r[1], r[0]))
        return dict(rule=WORD, format="turmite-golly-state-v1", step=step, head=[x, y, h, 1], cells=cells)

    assert state(start) == json.loads((DIR / "golly-seed.json").read_text())
    events = []
    for _ in range(g["steps_from_seed"]):
        assert max(abs(x-cx), abs(y-cy)) < 32
        c = tape.get((x, y), 0)
        events.append((x, y, h, c))
        tape[x, y] = (c+1) % 16
        h = (h + (1 if (WORD*2)[c] == "R" else -1)) % 4
        dx, dy = DELTAS[h]
        x += dx
        y += dy
    assert len(events) == 2258
    for word in cert["rules"]:
        check_events([(x, y, h, c % len(word)) for x, y, h, c in events], start, word, cert["rules"][word])
    final = state(start + len(events))
    end = g["continuation"]
    assert (final["step"], final["head"][:3], len(final["cells"])) == (
        end["step"], end["head"], end["nonzero_cells"])
    raw = json.dumps(final, sort_keys=True, separators=(",", ":")) + "\n"
    assert hashlib.sha256(raw.encode()).hexdigest() == end["canonical_sha256"]


def survey(cert, target, args):
    info = cert["survey"]
    with gzip.open(DIR / "volunteers.csv.gz", "rt") as f:
        rows = list(csv.DictReader(f))
    mapping = {int(r["number"]): int(r["id"]) for r in rows}
    assert len(rows) == len(mapping) == info["rows"] == 1515
    assert Counter(mapping.values()) == {18992: 747, 19347: 768}
    if args.map:
        meta = info["maps"]["2026-11-28"]
        assert sha(args.map) == meta["sha256"]
        with gzip.open(args.map, "rb") as f:
            selected = {}
            for i, line in enumerate(f, 1):
                if line.strip() in (b"18992", b"19347"):
                    selected[i] = int(line)
            assert i == meta["rows"] and selected == mapping

    cache, result, drawings = {}, Counter(), Counter()
    for r in rows:
        word, u = r["word"], r["turns"]
        assert volunteer_word(int(r["number"])) == word and len(u) == P
        spin = 36 if r["id"] == "18992" else -36
        assert int(r["winding"]) == spin and u.count("R") - u.count("L") == spin * 4
        assert abs(int(r["dx"])) == abs(int(r["dy"])) == 4
        cycle = shape_word(u)
        if cycle not in cache:
            assert len(primitive(u)) == P
            drawing = draw_id(edge_pattern(u))
            assert common_strip_match(target, u) == (drawing == cert["drawing"])
            cache[cycle] = (digest(cycle), drawing)
        assert (r["traversal"], r["drawing"]) == cache[cycle]
        drawings[r["drawing"]] += 1
        if r["drawing"] == cert["drawing"]:
            result[r["traversal"]] += 1
        if args.numbered:
            got = subprocess.check_output([args.numbered.resolve(), r["number"], "564", "4", "4",
                                           r["winding"], r["clock"]], text=True)
            assert got.split() == [r["clock"], r["dx"], r["dy"], u]
    assert len(cache) == info["traversals"] == 49
    assert len({v[1] for v in cache.values()}) == info["drawings"] == 29
    assert drawings[cert["examples"][2]["drawing"]] == 361
    assert result[cert["examples"][1]["traversal"]] == 249
    assert result == info["same_drawing"] and result[cert["traversal"]] == 548
    assert len(result) == 2 and sum(result.values()) == 797
    return {int(r["number"]): r for r in rows}


def verify(args):
    cert = json.loads((DIR / "certificate.json").read_text())
    for name, expected in cert["sha256"].items():
        assert sha(DIR / name) == expected
    assert set(cert["rules"]) == {WORD, WORD*2}
    proofs = {r["rule"]: r for r in json.loads((DATA / "proof-records.json").read_text())}
    atlas = {r["rule"]: r for r in read_rows(DATA / "highways.csv")}
    cycles = []
    for w, r in cert["rules"].items():
        file = DATA / "traces" / (w + ".csv")
        assert sha(file) == r["trace_sha256"] == proofs[w]["trace_sha256"]
        assert proofs[w]["certified_from"] == r["certified_from"] == 9528889344
        assert [int(atlas[w][k]) for k in ("path_onset", "pose_onset", "full_onset", "least_period", "dx", "dy")] == [
            r["path_onset"], r["pose_onset"], r["full_onset"], r["period"], r["dx"], r["dy"]]
        cycles.append(check_start(w, r, read_trace(w), file, args.replay))
    a, double = cycles
    assert len(a) == P and double == a
    assert walk(a)[:-1] == [(x, y) for x, y, h, c in read_trace(WORD)]
    reads = [(c, d) for (*_, c), (*_, d) in zip(read_trace(WORD), read_trace(WORD*2))]
    assert all(c == d % 8 for c, d in reads) and sum(c != d for c, d in reads) == 47
    assert (DATA / "traces" / (WORD + ".csv")).read_bytes() == (DATA / "single-right/field-LRRRLRRL.csv").read_bytes()
    report, = read_rows(DIR / "mcnamara-recheck.csv")
    assert report["rule"] == WORD.translate(MIRROR)
    assert [int(report[k]) for k in ("period", "dx", "dy", "onset")] == [P, 4, -4, 9528886230]
    pattern = edge_pattern(a)
    assert pattern[:2] == (2, 2) and len(pattern[2]) == cert["edges_per_repeat"] == 80
    assert draw_id(pattern) == cert["drawing"] and digest(shape_word(a)) == cert["traversal"]
    with gzip.open(DATA / "shape-review" / cert["sources"]["volunteer_archive"], "rt") as f:
        archive = list(csv.DictReader(f))
    numbered = {r["number"]: r for r in json.loads((DIR / "live.json").read_text())}
    assert numbered[145]["id"] == numbered[37265]["id"] == 0
    for line in cert["sources"]["volunteer_lines"]:
        entry = archive[line-2]
        ref = numbered[int(entry["number"])]
        assert int(entry["id"]) == ref["id"] and int(entry["published_period"]) == ref["period"] == P
        assert abs(int(entry["dx"])) == abs(int(entry["dy"])) == 4
        assert int(entry["winding"]) == ref["winding"]
        assert len(edge_pattern(entry["turns"])[2]) == {2: 28, 68: 104}[abs(ref["winding"])]
        assert not common_strip_match(a, entry["turns"])
    forward_checks(cert, args.forward)
    records = survey(cert, a, args)
    examples = {}
    for r in cert["examples"]:
        n, word = r["number"], r["word"]
        file = DIR / (str(n) + ".csv")
        trace = [tuple(int(v[k]) for k in ("x", "y", "incoming_heading", "read")) for v in read_rows(file)]
        u = check_start(word, r, trace, file, args.replay)
        s = records[n]
        assert int(s["id"]) == r["id"] and s["word"] == word
        assert r["traversal"] == s["traversal"] == digest(shape_word(u))
        assert r["drawing"] == s["drawing"] and r["reflect"] == (r["winding"] < 0)
        assert r["certified_from"] == int(s["clock"])
        shift = (r["certified_from"] - r["full_onset"]) % P
        assert u[shift:] + u[:shift] == s["turns"]
        if r["reflect"]:
            u = u.translate(MIRROR)
        k = r["phase"]
        aligned = u[k:] + u[:k]
        assert sum(x != y for x, y in zip(a, aligned)) == r["turn_differences"]
        assert common_strip_match(a, u) == (n in (1206673, 2494062))
        examples[n] = aligned
    assert examples[1206673] == a
    assert len({shape_word(u) for u in examples.values()}) == 4
    assert common_strip_match(examples[3960430], examples[11346321])
    assert {requirements(u, WORD)[0] for u in examples.values()} == {"LRRRLRRLLRR"}
    assert all(requirements(u, WORD)[1] == requirements(a, WORD)[1] for u in examples.values())
    b = examples[2494062]
    assert min(sum(x != y for x, y in zip(a, u[j:]+u[:j]))
               for u in (b, b.translate(MIRROR)) for j in range(P)) == 74
    compare(a, b)
    print("Two atlas rules, four numbered witnesses, 1,515 comparison records and all cyclic windows verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, help="replay.cpp executable")
    parser.add_argument("--forward", type=Path, help="check_period564_forward.c executable")
    parser.add_argument("--map", type=Path, help="28 November 2026 rules file (510M.csv.gz)")
    parser.add_argument("--numbered", type=Path, help="shape_replay.cpp executable for the full survey")
    verify(parser.parse_args())
