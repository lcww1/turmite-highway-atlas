"""Audit the 40-edge drawing, its two atlas traversals and eight comparison cycles."""
import argparse
import csv
import gzip
import hashlib
import json
import subprocess
from pathlib import Path

from build_shape_index import digest, draw_id
from scan_shape_sources import requirements, volunteer_word
from shape_geometry import DELTAS, MIRROR, edge_pattern, shape_word, vertices
from verify import check_trace, read_trace
from verify_period332 import required_opening, sha
from verify_shapes import common_strip_match, read_rows
from verify_short_rules import verify_endpoint

DATA = Path(__file__).resolve().parents[1] / "data"
DIR = DATA / "period-196"
SHORT, LONG = "LLRLRLR", "LLLLLLLLLLRLRLLR"
KEYS = ("path_onset", "pose_onset", "full_onset")


def possible(prefix):
    # Each length determines at most one L-first candidate in either orientation.
    assert len(prefix) >= 16
    if prefix[0] == "R":
        prefix = prefix.translate(MIRROR)
    return [prefix[:k] for k in range(1, 17) if (prefix[:k] * len(prefix)).startswith(prefix)]


def check_start(word, r, rows, file, replay):
    check_trace(word, rows, r["dx"], r["dy"])
    assert len(rows) == r["period"]
    if replay:
        result = subprocess.run([replay.resolve(), word, str(r["period"]), str(r["dx"]),
                                 str(r["dy"]), str(r["certified_from"])], capture_output=True, check=True)
        assert result.stdout == file.read_bytes()
        assert result.stderr.decode().split() == ["onsets", *(str(r[k]) for k in KEYS)]
    return "".join(word[c] for x, y, h, c in rows)


def check_events(events, start, word, r):
    # Last failed comparison in each projection, followed by at least two periods.
    p = r["period"]
    shifted = [(x - r["dx"], y - r["dy"], h, c) for x, y, h, c in events[p:]]
    for size, key in enumerate(KEYS, 2):
        last = max(i for i, (a, b) in enumerate(zip(events, shifted)) if a[:size] != b[:size])
        assert start + last + 1 == r[key]
    i = r["full_onset"] - start
    assert len(events) >= i + 2 * p and events[i:i+p] == read_trace(word)


def forward_checks(cert, forward):
    # Independent forward walk across the short-rule onset, retaining both counters.
    crop = json.loads((DIR / "neighbourhood.json").read_text())
    if forward:
        assert json.loads(subprocess.check_output([forward.resolve()])) == crop
    g = cert["golly"]
    verify_endpoint(SHORT, g["from_blank"])
    x, y, h, ant = crop["head"]
    cx, cy, start = x, y, crop["step"]
    assert start == 1880688043 and crop["radius"] == 32 and ant == 1
    board = {(a, b): c for a, b, c in crop["cells"]}
    assert len(board) == len(crop["cells"]) and all(0 < c < 14 for c in board.values())

    def reduce_state(step):
        cells = sorted(([a, b, v % 7] for (a, b), v in board.items() if v % 7),
                       key=lambda cell: (cell[1], cell[0]))
        return dict(format="turmite-golly-state-v1", rule=SHORT, step=step, head=[x, y, h, 1], cells=cells)

    assert reduce_state(start) == json.loads((DIR / g["seed"]).read_text())
    events = []
    for _ in range(g["steps_from_seed"]):
        assert max(abs(x - cx), abs(y - cy)) < 32
        c = board.get((x, y), 0)
        events.append((x, y, h, c))
        h = (h + (1 if (SHORT * 2)[c] == "R" else -1)) % 4
        board[x, y] = (c + 1) % 14
        dx, dy = DELTAS[h]
        x += dx
        y += dy
    state = reduce_state(start + len(events))
    end = g["continuation"]
    assert [state["step"], state["head"][:3], len(state["cells"])] == [end["step"], end["head"], end["nonzero_cells"]]
    encoded = json.dumps(state, sort_keys=True, separators=(",", ":")) + "\n"
    assert hashlib.sha256(encoded.encode()).hexdigest() == end["canonical_sha256"]
    for word in (SHORT, SHORT * 2):
        projected = [(a, b, d, c % len(word)) for a, b, d, c in events]
        check_events(projected, start, word, cert["rules"][word])

    # The 880-move route settles early enough to check from blank in Python.
    board, events = {}, []
    x = y = h = 0
    for _ in range(7920):
        c = board.get((x, y), 0)
        events.append((x, y, h, c))
        board[x, y] = (c + 1) % 16
        h = (h + (1 if LONG[c] == "R" else -1)) % 4
        dx, dy = DELTAS[h]
        x += dx
        y += dy
    check_events(events, 0, LONG, cert["rules"][LONG])


def check_sources(cert, cycles, args):
    report, = read_rows(DIR / "mcnamara-recheck.csv")
    assert report["rule"] == SHORT.translate(MIRROR)
    assert [int(report[k]) for k in ("period", "dx", "dy", "onset")] == [196, -2, 2, 1880688044]
    t = cycles[SHORT]
    prefix, hist = requirements(t, SHORT)
    assert prefix == cert["rules"][SHORT]["opening"]
    assert {a[0] for a in cert["signed_histograms"]} == {11470, 15349}
    for _, p, dx, dy, spin, counts, i in cert["signed_histograms"]:
        assert (p, dx, dy, abs(spin)) == (196, 2, 2, 13)
        assert counts == (hist if i == 198 else [-v for v in hist])
    assert [r["number"] for r in cert["matching_196"]] == [316843, 469588]
    for r in cert["matching_196"]:
        assert volunteer_word(r["number"]) == r["word"]
        path = DIR / (str(r["number"]) + ".csv")
        rows = [tuple(int(a[k]) for k in ("x", "y", "incoming_heading", "read")) for a in read_rows(path)]
        u = check_start(r["word"], dict(r, period=196, certified_from=r["clock"]), rows, path, args.replay)
        assert common_strip_match(t, u) and shape_word(t) == shape_word(u)
        assert (u.count("R") - u.count("L")) == 4 * r["winding"]
        if r["reflect"]:
            u = u.translate(MIRROR)
        j = r["phase"]
        assert u[j:] + u[:j] == t
    if args.maps:
        for date, info in cert["numbered_maps"].items():
            file = args.maps / (str(info["rows"] // 1000000) + "M.csv.gz")
            assert sha(file) == info["sha256"]
            with gzip.open(file, "rt") as f:
                values = [int(next(f)) for _ in range(469588)]
                for r in cert["matching_196"]:
                    assert date in r["maps"] and values[r["number"] - 1] == r["id"]

    # Resolve every citation back to a specific archived row and count cycles
    # modulo phase and L/R reflection. Equal periods alone do not suffice.
    citations = read_rows(DIR / "earlier.csv")
    assert len({r["number"] for r in citations}) == len(citations) == 11
    external = set()
    for name in {r["archive"] for r in citations}:
        with gzip.open(DATA / "shape-review" / name, "rt") as f:
            lines = list(csv.DictReader(f))
        for ref in (r for r in citations if r["archive"] == name):
            r = lines[int(ref["line"]) - 2]
            assert [r[k] for k in ("number", "word", "id", "published_period", "winding")] == [
                ref[k] for k in ("number", "word", "highway_id", "period", "winding")]
            assert r["word"] == volunteer_word(int(r["number"]))
            u = r["turns"]
            assert digest(shape_word(u)) == ref["traversal_id"]
            assert edge_pattern(u) == edge_pattern(t) and common_strip_match(t, u)
            pts = vertices(u)
            dx, dy = pts.pop()
            prefix, _ = required_opening(pts, u, dx, dy)
            if r["number"] == "37888":
                assert possible(prefix) == [LONG] and shape_word(u) == shape_word(cycles[LONG])
            else:
                assert len(u) == 324 and not possible(prefix)
                external.add(shape_word(u))
            if args.numbered:
                major, minor = sorted((abs(dx), abs(dy)), reverse=True)
                result = subprocess.check_output([args.numbered.resolve(), r["number"], r["published_period"],
                                                  str(major), str(minor), r["winding"], r["clock"]], text=True)
                assert result.split() == [r[k] for k in ("clock", "dx", "dy", "turns")]
    assert len(external) == 8 and len(external.union(map(shape_word, cycles.values()))) == 10


def verify(args):
    cert = json.loads((DIR / "certificate.json").read_text())
    for name, expected in cert["sha256"].items():
        assert sha(DIR / name) == expected
    records = {a["rule"]: a for a in read_rows(DATA / "highways.csv")}
    proof = {p["rule"]: p for p in json.loads((DATA / "proof-records.json").read_text())}
    cycles = {}
    for word, r in cert["rules"].items():
        path = DATA / "traces" / (word + ".csv")
        assert sha(path) == r["trace_sha256"] == proof[word]["trace_sha256"]
        assert r["certified_from"] == proof[word]["certified_from"]
        for k in (*KEYS, "dx", "dy"):
            assert int(records[word][k]) == r[k]
        trace = read_trace(word)
        t = check_start(word, r, trace, path, args.replay)
        cycles[word] = t
        pattern = edge_pattern(t)
        assert pattern[:2] == (2, 2) and len(pattern[2]) == 40
        assert draw_id(pattern) == cert["drawing"] and digest(shape_word(t)) == r["traversal"]
        prefix, witness = required_opening([(x, y) for x, y, h, c in trace], t, r["dx"], r["dy"])
        assert prefix == r["opening"] and witness == r["witness"]
        assert possible(prefix) == ([LONG] if word == LONG else [SHORT, SHORT * 2])
    assert cycles[SHORT] == cycles[SHORT * 2]
    assert sum(a != b for a, b in zip(read_trace(SHORT), read_trace(SHORT * 2))) == 62
    forward_checks(cert, args.forward)
    check_sources(cert, cycles, args)
    print("Three atlas rules, two 196-move witnesses, eight 324-move orders and one 880-move order verified.")
    if args.forward and args.numbered and args.replay:
        print("Blank replays, independent forward walk and archived numbered traces reproduced.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, help="compiled replay.cpp")
    parser.add_argument("--numbered", type=Path, help="compiled shape_replay.cpp")
    parser.add_argument("--forward", type=Path, help="compiled check_period196_forward.c")
    parser.add_argument("--maps", type=Path, help="directory of pinned 200M, 500M and 510M csv.gz files")
    verify(parser.parse_args())
