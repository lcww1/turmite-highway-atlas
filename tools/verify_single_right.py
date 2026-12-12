"""Check the ten blank-start periods, their square loops and the source review."""
import argparse
import csv
import gzip
import hashlib
import json
import subprocess
from collections import defaultdict
from pathlib import Path

from build_shape_index import digest, draw_id
from scan_shape_sources import volunteer_word
from shape_geometry import DELTAS, MIRROR, edge_pattern, least_rotation, primitive, shape_word
from verify import check_trace, read_trace
from verify_period332 import required_opening, sha
from verify_shapes import common_strip_match, read_rows
from verify_short_rules import verify_endpoint

DATA = Path(__file__).resolve().parents[1] / "data"
DIR = DATA / "single-right"
EVIDENCE = DATA / "coverage/evidence"
KEYS = ("path_onset", "pose_onset", "full_onset")
NEW = (12, 14, 15, 16)


def rule(n):
    return "L" * (n - 2) + "RL"


def decompose(turns):
    # Start at a right turn so that a left run crossing phase zero stays intact.
    i = turns.index("R")
    t = turns[i:] + turns[:i]
    gaps = [len(block) for block in t[1:].split("R")]
    reduced = "".join("R" + "L" * (gap % 4) for gap in gaps)
    return sum(gap // 4 for gap in gaps), least_rotation(reduced)


def replay(path, word, r, trace):
    result = subprocess.run([path.resolve(), word, str(r["period"]), str(r["dx"]), str(r["dy"]),
                             str(r["certified_from"])], capture_output=True, check=True)
    assert result.stdout == trace.read_bytes(), word
    assert result.stderr.decode().split() == ["onsets", *(str(r[k]) for k in KEYS)], word


def window(events, start, word, r):
    p = r["period"]
    shifted = [(x-r["dx"], y-r["dy"], h, c) for x, y, h, c in events[p:]]
    for width, key in enumerate(KEYS, 2):
        last = max(i for i, (a, b) in enumerate(zip(events, shifted)) if a[:width] != b[:width])
        assert start + last + 1 == r[key], (word, key)
    offset = r["full_onset"] - start
    assert len(events) >= offset + 3*p and events[offset:offset+p] == read_trace(word)


def check_eight(cert, forward):
    g = cert["golly"]
    word = rule(8)
    verify_endpoint(word, g["from_blank"])
    crop = json.loads((DIR / "neighbourhood.json").read_text())
    start = crop["step"]
    assert start == 5731780242 and crop["radius"] == 32
    if forward:
        assert json.loads(subprocess.check_output([forward.resolve(), "0", str(start), "0"])) == crop
    x, y, h, ant = crop["head"]
    cx, cy = x, y
    board = {(a, b): c for a, b, c in crop["cells"]}
    assert ant == 1 and len(board) == len(crop["cells"]) and all(0 < c < 16 for c in board.values())

    def state(step):
        cells = sorted(([a, b, c % 8] for (a, b), c in board.items() if c % 8), key=lambda v: (v[1], v[0]))
        return dict(format="turmite-golly-state-v1", step=step, head=[x, y, h, 1], rule=word, cells=cells)

    assert state(start) == json.loads((DIR / "golly-seed.json").read_text())
    events = []
    for _ in range(g["steps_from_seed"]):
        assert max(abs(x - cx), abs(y - cy)) < 32
        c = board.get((x, y), 0)
        events.append((x, y, h, c))
        board[x, y] = (c+1) % 16
        h = (h + (1 if (word*2)[c] == "R" else -1)) % 4
        dx, dy = DELTAS[h]
        x += dx
        y += dy
    for w in (word, word*2):
        window([(a, b, d, c % len(w)) for a, b, d, c in events], start, w, cert["rules"][w])
    assert sum(a != b for a, b in zip(read_trace(word), read_trace(word*2))) == 160
    final = state(start + len(events))
    end = g["continuation"]
    assert (final["step"], final["head"][:3], len(final["cells"])) == (
        end["step"], end["head"], end["nonzero_cells"])
    encoded = json.dumps(final, sort_keys=True, separators=(",", ":")) + "\n"
    assert hashlib.sha256(encoded.encode()).hexdigest() == end["canonical_sha256"]


def field_checks(cert, args, atlas):
    ledger = EVIDENCE / "field-highways.csv"
    assert sha(ledger) == cert["sources"]["field_table_sha256"]
    expected = defaultdict(list)
    if args.field:
        folder = args.field / "data/short-sweep"
        assert (folder / "highways.csv").read_bytes() == ledger.read_bytes()
        assert sha(folder / "periods.csv") == cert["sources"]["field_periods_sha256"]
        for row in read_rows(folder / "periods.csv"):
            expected[row.pop("rule")].append(row)
    entries = read_rows(ledger)
    assert len({r["rule"] for r in entries}) == len(entries) == 45
    for r in entries:
        word = r["rule"]
        if word in atlas:
            a = atlas[word]
            path = DATA / "traces" / (a["trace_rule"] + ".csv")
            assert [a[k] for k in ("least_period", "dx", "dy", *KEYS)] == [
                r[k] for k in ("period", "dx", "dy", "path", "pose", "full")]
        else:
            path = DIR / ("field-" + word + ".csv")
            if args.field_replay:
                replay(args.field_replay, word, dict(r, certified_from=r["detected"], path_onset=r["path"],
                                                     pose_onset=r["pose"], full_onset=r["full"]), path)
        physical = read_rows(path)
        assert len(physical) == int(r["period"])
        if args.field:
            assert physical == expected[word]


def check_dumps(folder, sources):
    for name, stats in sources["dumps"].items():
        path = folder / name
        assert sha(path) == stats["sha256"]
        selected = defaultdict(list)
        key = "hist" if "_hist" in name else "descriptors"
        with gzip.open(path, "rt") as stream:
            for lineno, line in enumerate(stream, 1):
                tokens = line.rstrip().split("\t") if key == "hist" else line.split()
                i, p, dx, dy, wind = map(int, tokens[:5])
                if not (dx == dy and dx > 0 and dx % 2 == 0):
                    continue
                k = dx // 2
                n = (p // k + 52) // 56
                if 7 <= n <= 16 and p == k*(56*n-52) and abs(wind) == k*(14*n-34):
                    row = [i, p, dx, dy, wind]
                    if key == "hist":
                        row.extend([json.loads(tokens[5]), tokens[6]])
                    selected[n].append(row)
        assert lineno == stats["rows"]
        for n in range(7, 17):
            assert selected[n] == sources["screen"][str(n)][key]


def check_sources(cert, cycles, args):
    sources = cert["sources"]
    screen = sources["screen"]
    live = {v["number"]: v for v in json.loads((DIR / "live.json").read_text())}
    assignments = {int(r["number"]): r for r in read_rows(EVIDENCE / "assignments.csv")}
    for n in NEW:
        number = 3 * 2**(n-2) - 1
        assert volunteer_word(number) == rule(n).translate(MIRROR)
        assert live[number]["id"] == live[number]["period"] == 0
        assert all(int(v) == 0 for k, v in assignments[number].items() if k != "number")
        assert not any(screen[str(n)].values())
    for n in (8, 10):
        mirror = rule(n).translate(MIRROR)
        report, = read_rows(DIR / (mirror + ".csv"))
        r = cert["rules"][rule(n)]
        assert report["rule"] == mirror
        assert [int(report[k]) for k in ("period", "dx", "dy", "onset")] == [
            r["period"], -r["dx"], -r["dy"], r["path_onset"]]
    witnesses = json.loads((DIR / "witnesses.json").read_text())
    for w in witnesses:
        cycle = w["turns"]
        assert len(cycle) == w["period"] and cycle.count("R")-cycle.count("L") == 4*w["winding"]
        if w["number"] in (1535, 6143):
            n = 11 if w["number"] == 1535 else 13
            assert shape_word(cycle) == shape_word(cycles[n])
        elif w["number"] == 11:
            assert all(common_strip_match(cycle, t) and shape_word(cycle) != shape_word(t)
                       for t in cycles.values())
        else:
            assert w["id"] in (161856, 440823) and not common_strip_match(cycle, cycles[8])
        if args.numbered:
            got = subprocess.check_output([args.numbered.resolve(), *(str(w[k]) for k in
                ("number", "period", "major", "minor", "winding", "clock"))], text=True)
            assert got.split() == [str(w[k]) for k in ("clock", "dx", "dy", "turns")]
    for name, stats in sources["samples"].items():
        if name == "seeds.tsv":
            if not args.mcnamara:
                continue
            path = args.mcnamara / "experiments/archive/2026-10-highway-preconditions/results/seeds.tsv"
        else:
            path = DATA / "shape-review" / name
        assert sha(path) == stats["sha256"]
        with (path.open() if name == "seeds.tsv" else gzip.open(path, "rt")) as f:
            for i, row in enumerate(csv.DictReader(f, delimiter="\t" if name == "seeds.tsv" else ","), 1):
                t = row["highway_word" if name == "seeds.tsv" else "turns"]
                for n in (8, 10, *NEW):
                    if len(t) % len(cycles[n]) == 0:
                        assert shape_word(t) != shape_word(cycles[n])
            assert i == stats["rows"]
    if args.dumps:
        check_dumps(args.dumps, sources)


def verify(args):
    cert = json.loads((DIR / "certificate.json").read_text())
    for name, expected in cert["sha256"].items():
        assert sha(DIR / name) == expected
    atlas = {v["rule"]: v for v in read_rows(DATA / "highways.csv")}
    proofs = {r["rule"]: r for r in json.loads((DATA / "proof-records.json").read_text())}
    cycles, residues = {}, set()
    assert set(cert["rules"]) == {rule(n) for n in range(7, 17)} | {rule(8)*2}
    for w, r in cert["rules"].items():
        n, p = r["base_length"], r["period"]
        assert w == rule(n) or (n == 8 and w == rule(8)*2)
        assert proofs[w]["certified_from"] == r["certified_from"]
        assert atlas[w]["least_period"] == str(p)
        assert all(int(atlas[w][k]) == r[k] for k in (*KEYS, "dx", "dy"))
        path = DATA / "traces" / (w + ".csv")
        assert sha(path) == r["trace_sha256"]
        trace = read_trace(w)
        check_trace(w, trace, r["dx"], r["dy"])
        t = "".join(w[c] for x, y, h, c in trace)
        assert len(t) == p == 56*n-52 and t.count("R") == 42
        assert abs(r["dx"]) == abs(r["dy"]) == 2
        loops, residue = decompose(t)
        assert loops == 14*n-30 and len(residue) == 68 and len(primitive(residue)) == 34
        residues.add(residue)
        shape = edge_pattern(t)
        assert shape[:2] == (1, 1) and len(shape[2]) == 20 and draw_id(shape) == cert["drawing"]
        assert digest(shape_word(t)) == r["traversal"]
        opening, example = required_opening([(x, y) for x, y, h, c in trace], t, r["dx"], r["dy"])
        assert opening == rule(n)*4 == r["opening"] and example["site"] == r["site"]
        if args.replay:
            replay(args.replay, w, dict(r, certified_from=r.get("replay_from", r["certified_from"])), path)
        if args.forward and n != 8:
            start = r["path_onset"] - 1
            result = subprocess.check_output([args.forward.resolve(), str(n), str(start),
                                              str(3*p + r["full_onset"] - start)], text=True)
            window([tuple(map(int, line.split(","))) for line in result.splitlines()], start, w, r)
        if n in cycles:
            assert cycles[n] == t
        cycles[n] = t
    assert set(cycles) == set(range(7, 17)) and len(residues) == 1
    check_eight(cert, args.forward)
    check_sources(cert, cycles, args)
    field_checks(cert, args, atlas)
    print("Ten periods, 20 edges, one common 68-turn sequence, two Golly endpoints and 45 Field Atlas records checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, help="replay.cpp executable for eleven literal blank starts")
    parser.add_argument("--forward", type=Path, help="check_single_right.c executable")
    parser.add_argument("--numbered", type=Path, help="shape_replay.cpp executable")
    parser.add_argument("--field-replay", type=Path, help="replay.cpp executable for three additional Field Atlas cases")
    parser.add_argument("--field", type=Path, help="Field Atlas checkout at 418d722")
    parser.add_argument("--mcnamara", type=Path, help="turmite-autoresearch checkout at a9dfa4d")
    parser.add_argument("--dumps", type=Path, help="directory containing the two pinned volunteer dumps")
    verify(parser.parse_args())
