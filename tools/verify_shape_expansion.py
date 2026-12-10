"""Check the first added drawing, both known traversals and the long comparison."""
import argparse
import csv
import hashlib
import json
import subprocess
from collections import deque
from pathlib import Path

from build_shape_index import draw_id
from long_traversals import comparison, turns
from shape_geometry import DELTAS, MIRROR, edge_pattern, shape_word
from verify_shapes import common_strip_match, read_rows
from verify_short_rules import source_row

ROOT = Path(__file__).resolve().parents[1]


def forward_onsets(r):
    """Independent unbounded forward replay. Keep a period of events and each last mismatch."""
    p, dx, dy = r["period"], r["dx"], r["dy"]
    ring = deque()
    last = [-1, -1, -1]
    board = {}
    x = y = h = 0
    word = r["rule"]
    for t in range(r["certified_from"] + p + 1):
        color = board.get((x, y), 0)
        current = (x, y, h, color)
        if len(ring) == p:
            earlier = ring.popleft()
            translated = (x-dx, y-dy, h, color)
            for i, fields in enumerate((2, 3, 4)):
                if translated[:fields] != earlier[:fields]:
                    last[i] = t-p
        ring.append(current)
        h = (h + (1 if word[color] == "R" else -1)) % 4
        board[x, y] = (color+1) % len(word)
        ax, ay = DELTAS[h]
        x += ax
        y += ay
    return [n+1 for n in last]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, help="compiled tools/replay.cpp")
    parser.add_argument("--mcnamara", type=Path, help="checked-out pinned McNamara source")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    first = json.loads((ROOT / "data/shape-index/first-addition.json").read_text())
    long_pair = json.loads((ROOT / "data/shape-review/long-comparison.json").read_text())
    catalogue = {r["rule"]:r for r in read_rows(ROOT / "data/highways.csv")}
    members = {r["rule"]:r for r in read_rows(ROOT / "data/shape-members.csv")}
    assert catalogue.keys() == members.keys()
    proofs = json.loads((ROOT / "data/proof-records.json").read_text())
    edition_reps = {catalogue[r["rule"]]["trace_rule"] for r in proofs
                    if r.get("edition") in (None, "v1.2.0", "v1.3.0")}
    members = {w:r for w,r in members.items() if r["trace_rule"] in edition_reps}
    shapes = {r["shape_id"] for r in members.values()}
    cycles = {r["traversal_id"] for r in members.values()}
    assert (len(shapes), len(cycles), len(members)) == (65, 146, 3286)
    new_words = {r["rule"] for r in first["members"]}
    assert new_words == {w for w,m in members.items() if m["shape_id"] == first["shape_id"]}
    assert len({m["shape_id"] for w,m in members.items() if w not in new_words}) == first["old_shapes"] == 64
    traces = []
    for r in first["members"] + long_pair["members"]:
        word = r["rule"]
        trace = ROOT / r["trace"]
        p, dx, dy = (r[k] for k in ("period","dx","dy"))
        assert hashlib.sha256(trace.read_bytes()).hexdigest() == r["trace_sha256"]
        expected = [r[k] for k in ("path_onset", "pose_onset", "full_onset")]
        if args.replay:
            proc = subprocess.run([args.replay.resolve(), word, *map(str,(p,dx,dy,r["certified_from"]))],
                                  check=True, capture_output=True)
            assert proc.stdout == trace.read_bytes() and proc.stderr.decode().split() == ["onsets", *map(str, expected)]
        if word not in new_words:
            continue
        seq = turns(word, trace)
        traces.append(seq)
        assert len(seq) == p and draw_id(edge_pattern(seq)) == first["shape_id"]
        assert forward_onsets(r) == expected
        assert [int(catalogue[word][k]) for k in ("path_onset", "pose_onset", "full_onset", "least_period", "dx", "dy")] == expected + [p,dx,dy]
        if args.mcnamara:
            cert = source_row(args.mcnamara,r["source_certificate"])
            seed = source_row(args.mcnamara,r["source_turns"])
            assert cert["rule"] == seed["rule"] == word.translate(MIRROR)
            assert cert["ok"] == "True" and [int(cert[k]) for k in ("P","dx","dy","onset")] == [p,-dx,-dy,expected[0]]
            assert shape_word(seq) == shape_word(seed["highway_word"])
    assert common_strip_match(*traces) and shape_word(traces[0]) != shape_word(traces[1])
    a,b = comparison()
    assert sum(a[k] != b[k] for k in a) == 495
    print("65 drawings, 146 atlas traversals, 3,286 rules. Both additions and the long comparison passed.")


if __name__ == "__main__":
    main()
