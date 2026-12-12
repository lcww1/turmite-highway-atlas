#!/usr/bin/env python3
"""Check the period-340 evidence. Supply both executables for full blank replays."""
import argparse
import csv
import gzip
import hashlib
import itertools
import json
import subprocess
from collections import Counter
from pathlib import Path

from build_shape_index import digest, draw_id
from shape_geometry import DELTAS, MIRROR, edge_pattern, shape_word
from verify_period332 import required_opening, sha
from verify_shapes import common_strip_match, read_rows
from verify_short_rules import verify_endpoint

DATA = Path(__file__).resolve().parents[1] / "data"
FOLDER = DATA / "period-340"
WORD = "LLLLLRL"
PERIOD = 340


def reduced(board, x, y, h, step):
    cells = sorted(([a, b, v % 7] for (a, b), v in board.items() if v % 7),
                   key=lambda cell: (cell[1], cell[0]))
    return dict(format="turmite-golly-state-v1", rule=WORD, step=step, head=[x, y, h, 1], cells=cells)


def check_window(cert, forward):
    # The fourteen-state walk projects to the seven-state walk at every move.
    crop = json.loads((FOLDER / "neighbourhood.json").read_text())
    if forward:
        assert json.loads(subprocess.check_output([forward.resolve()])) == crop
    g = cert["golly"]
    verify_endpoint(WORD, g["from_blank"])
    x, y, h, ant = crop["head"]
    cx, cy = x, y
    start, radius = crop["step"], crop["radius"]
    assert start == 2380778933 and radius == 32 and ant == 1
    board = {(a, b): v for a, b, v in crop["cells"]}
    assert len(board) == len(crop["cells"]) and all(0 < v < 14 for v in board.values())
    assert reduced(board, x, y, h, start) == json.loads((FOLDER / g["seed"]).read_text())
    events = []
    for _ in range(g["steps_from_seed"]):
        assert abs(x - cx) < radius and abs(y - cy) < radius
        colour = board.get((x, y), 0)
        events.append((x, y, h, colour))
        h = (h + (1 if (WORD * 2)[colour] == "R" else -1)) % 4
        board[x, y] = (colour + 1) % 14
        dx, dy = DELTAS[h]
        x += dx
        y += dy
    last = reduced(board, x, y, h, start + len(events))
    endpoint = g["continuation"]
    assert (last["step"], last["head"][:3], len(last["cells"])) == (
        endpoint["step"], endpoint["head"], endpoint["nonzero_cells"])
    encoded = json.dumps(last, sort_keys=True, separators=(",", ":")) + "\n"
    assert hashlib.sha256(encoded.encode()).hexdigest() == endpoint["canonical_sha256"]
    late = [(start + i, c, d) for i, ((_, _, _, c), (_, _, _, d)) in
            enumerate(zip(events, events[PERIOD:])) if start + i >= 2380779256 and c != d]
    assert late == [(2380779270, 13, 6), (2380779271, 7, 0)]
    return start, events


def check_rules(cert, start, events, replay):
    records = {r["rule"]: r for r in read_rows(DATA / "highways.csv")}
    proofs = {p["rule"]: p for p in json.loads((DATA / "proof-records.json").read_text())}
    geom = cert["comparison"]
    assert (cert["period"], cert["dx"], cert["dy"]) == (PERIOD, 2, 2)
    assert list(cert["spellings"]) == [WORD, WORD * 2]
    for word, evidence in cert["spellings"].items():
        row = records[word]
        table = [(x, y, h, c % len(word)) for x, y, h, c in events]
        # One move after the last failed comparison gives the onset in each column.
        shifted = [(x - 2, y - 2, h, c) for x, y, h, c in table[PERIOD:]]
        times = [start + 1 + max(i for i, (a, b) in enumerate(zip(table, shifted))
                                if a[:size] != b[:size]) for size in (2, 3, 4)]
        keys = ("path_onset", "pose_onset", "full_onset")
        assert times == [evidence[k] for k in keys] == [int(row[k]) for k in keys]
        assert (row["least_period"], row["dx"], row["dy"], row["source"]) == ("340", "2", "2", cert["report"])
        path = DATA / "traces" / (word + ".csv")
        assert sha(path) == evidence["trace_sha256"] == proofs[word]["trace_sha256"]
        assert proofs[word]["certified_from"] == cert["certified_from"]
        trace = read_rows(path)
        assert [int(r["phase"]) for r in trace] == list(range(PERIOD))
        offset = times[2] - start
        assert len(table) >= offset + 2 * PERIOD
        for i, (x, y, h, c) in enumerate(table[offset:]):
            copy, phase = divmod(i, PERIOD)
            assert (x - 2 * copy, y - 2 * copy, h, c) == tuple(
                int(trace[phase][k]) for k in ("x", "y", "incoming_heading", "read"))
        turns = "".join(word[int(r["read"])] for r in trace)
        assert digest(shape_word(turns)) == geom["traversal"]
        assert draw_id(edge_pattern(turns)) == geom["drawing"]
        if word == WORD:
            points = [(int(r["x"]), int(r["y"])) for r in trace]
            prefix, witness = required_opening(points, turns, 2, 2)
            assert (prefix, witness) == (geom["required_opening"], geom["witness"])
            assert prefix == WORD * 4
        if replay:
            result = subprocess.run([replay.resolve(), word, "340", "2", "2", str(cert["certified_from"])],
                                    check=True, capture_output=True)
            assert result.stdout == path.read_bytes()
            assert result.stderr.decode().split() == ["onsets", *map(str, times)]
    for member in geom["previous_members"]:
        ref = records[member]["trace_rule"]
        earlier = "".join(ref[int(e["read"])] for e in read_rows(DATA / "traces" / (ref + ".csv")))
        assert common_strip_match(turns, earlier) and shape_word(turns) != shape_word(earlier)
    return turns


def check_sources(cert, turns, upstream):
    report, = read_rows(FOLDER / "mcnamara-recheck.csv")
    assert report["rule"] == WORD.translate(MIRROR)
    assert [int(report[k]) for k in ("period", "dx", "dy", "onset")] == [340, -2, -2, 2380778934]
    geom = cert["comparison"]
    prefix = geom["required_opening"]

    def fits(word):
        return (word * len(prefix)).startswith((prefix, prefix.translate(MIRROR)))

    assert geom["limit"] == 16
    words = ("L" + "".join(s) for n in range(16) for s in itertools.product("LR", repeat=n))
    assert [w for w in words if fits(w)] == [WORD, WORD * 2]
    reports = read_rows(FOLDER / "volunteer-records.csv")
    assert len({r["number"] for r in reports}) == len(reports) == sum(q["rows"] for q in geom["queries"]) == 22
    assert sorted({int(r["id"]) for r in reports}) == geom["compatible_ids"]
    assert Counter(int(r["winding"]) for r in reports) == {-64: 9, 64: 11, 128: 2}
    for r in reports:
        actual = format(int(r["number"]), "b")[::-1].translate(str.maketrans("01", "LR"))
        assert actual == r["word"] and not fits(actual)
        k = abs(int(r["winding"])) // 64
        assert [int(r[t]) for t in ("period", "major", "minor")] == [340 * k, 2 * k, 2 * k]

    def screen(rows, key):
        total = candidates = 0
        for row in rows:
            total += 1
            cycle = row[key]
            if len(cycle) % PERIOD == 0:
                candidates += 1
                assert shape_word(cycle) != shape_word(turns)
        return total, candidates

    for filename, stats in geom["sample_files"].items():
        with gzip.open(DATA / "shape-review" / filename, "rt") as f:
            assert screen(csv.DictReader(f), "turns") == (stats["rows"], stats["possible_periods"])
    if upstream:
        root = upstream / "experiments/archive"
        report_path = root / "2026-10-late-highway-board-check/results/recheck/RRRRRLR.csv"
        assert report_path.read_bytes() == (FOLDER / "mcnamara-recheck.csv").read_bytes()
        seeds = root / "2026-10-highway-preconditions/results/seeds.tsv"
        assert sha(seeds) == geom["seeds"]["sha256"]
        with seeds.open() as f:
            assert screen(csv.DictReader(f, delimiter="\t"), "highway_word")[0] == geom["seeds"]["rows"]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, help="compiled tools/replay.cpp")
    parser.add_argument("--forward", type=Path, help="compiled tools/check_period340_forward.c")
    parser.add_argument("--mcnamara", type=Path, help="turmite-autoresearch checkout at a9dfa4d")
    args = parser.parse_args()
    cert = json.loads((FOLDER / "certificate.json").read_text())
    for name, expected in cert["sha256"].items():
        assert sha(FOLDER / name) == expected
    start, events = check_window(cert, args.forward)
    turns = check_rules(cert, start, events, args.replay)
    check_sources(cert, turns, args.mcnamara)
    print("Verified both period-340 traces, onset window, Golly endpoint hashes and source comparisons.")
    if args.forward:
        print("Independent fourteen-state blank replay matched the archived neighbourhood.")
    if args.replay:
        print("Both blank-start propagation proofs and exact onset clocks reproduced.")
