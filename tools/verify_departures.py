"""Check blank starts, the departure sequence at a single site and the source records."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

from build_coverage import number
from build_shape_index import draw_id, digest
from scan_shape_sources import compatible, requirements, volunteer_word
from shape_geometry import DELTAS, MIRROR, edge_pattern, shape_word
from verify import read_trace
from verify_period196 import check_events, check_start, possible
from verify_period332 import required_opening, sha
from verify_shapes import common_strip_match, read_rows
from verify_short_rules import verify_endpoint

DATA = Path(__file__).resolve().parents[1] / "data"
WORDS = ["LLLLRRLR", "LLLLRLRR"]


def local_walk(folder, cert, exe):
    g = cert["golly"]
    word = g["rule"]
    verify_endpoint(word, g["from_blank"])
    crop = json.loads((folder / "neighbourhood.json").read_text())
    start = crop["step"]
    x, y, h, ant = crop["head"]
    cx, cy = x, y
    assert start + 1 == cert["rules"][word]["path_onset"] and ant == 1 and crop["radius"] == 48
    if exe:
        assert json.loads(subprocess.check_output([exe.resolve(), word, str(start)])) == crop
    tape = {(a, b): c for a, b, c in crop["cells"]}
    assert len(tape) == len(crop["cells"]) and all(0 < c < 16 for c in tape.values())

    def state(step):
        cells = sorted(([a, b, c % 8] for (a, b), c in tape.items() if c % 8), key=lambda r: (r[1], r[0]))
        return dict(rule=word, format="turmite-golly-state-v1", step=step, head=[x, y, h, ant], cells=cells)

    assert state(start) == json.loads((folder / "golly-seed.json").read_text())
    events = []
    for _ in range(g["steps_from_seed"]):
        assert max(abs(x - cx), abs(y - cy)) < crop["radius"]
        c = tape.get((x, y), 0)
        events.append((x, y, h, c))
        tape[x, y] = (c+1) % 16
        h = (h + (1 if (word*2)[c] == "R" else -1)) % 4
        dx, dy = DELTAS[h]
        x += dx
        y += dy
    assert len(events) == 4*cert["rules"][word]["period"] + 2
    for w, r in cert["rules"].items():
        check_events([(x, y, h, c % len(w)) for x, y, h, c in events], start, w, r)
    final = state(start + len(events))
    end = g["continuation"]
    assert (final["step"], final["head"][:3], len(final["cells"])) == (
        end["step"], end["head"], end["nonzero_cells"])
    encoded = json.dumps(final, sort_keys=True, separators=(",", ":")) + "\n"
    assert hashlib.sha256(encoded.encode()).hexdigest() == end["canonical_sha256"]


def prior_records(folder, t, prefix, args):
    earlier = json.loads((folder / "mcnamara-cycle.json").read_text())
    assert earlier["rule"] == "RRRRLRLL" and len(earlier["turns"]) == 996
    u = earlier["turns"].translate(MIRROR)
    j = earlier["phase"]
    assert u[j:] + u[:j] == t
    maps = json.loads((folder / "maps.json").read_text())
    dump = json.loads((folder / "dumps.json").read_text())
    ids = {int(r[0]): list(map(int, r[1:])) for r in dump["highways.csv.gz"]["matches"]}
    records = read_rows(folder / "comparisons.csv")
    assert len(records) == 41 and len(ids) == 4
    assert [[int(r["id"]), int(r["number"])] for r in records] == maps["2026-11-28"]["records"]
    matched = []
    for r in records:
        n, h = int(r["number"]), int(r["id"])
        p, a, b, spin = ids[h]
        assert p in (996, 2988) and a == b == 4*(p // 996) and abs(spin) == 95*(p // 996)
        assert r["word"] == volunteer_word(n) and r["winding"] == str(spin)
        v = r["turns"]
        assert len(v) == p == int(r["period"]) and v.count("R") - v.count("L") == 4*spin
        same = shape_word(v) == shape_word(t)
        assert same == bool(int(r["same_order"])) == compatible(r["word"], prefix)
        assert common_strip_match(v, t) == bool(int(r["same_drawing"])) == same
        if same:
            matched.append(n)
        if args.numbered:
            got = subprocess.check_output([args.numbered.resolve(), str(n), str(p), str(a),
                                           str(b), str(spin), r["clock"]], text=True)
            assert got.split() == [r["clock"], r["dx"], r["dy"], v]
    assert len(matched) == 32 and matched == maps["2026-11-28"]["compatible"]
    prior = json.loads((folder / "witness.json").read_text())
    assert prior["number"] == matched[0] == 17772335
    assert all([prior["id"], prior["number"]] in m["records"] for m in maps.values())
    trace = folder / "earlier.csv"
    events = [tuple(int(v[k]) for k in ("x", "y", "incoming_heading", "read")) for v in read_rows(trace)]
    v = check_start(prior["word"], prior, events, trace, args.replay)
    j = prior["phase"]
    assert prior["reflect"] and (v[j:] + v[:j]).translate(MIRROR) == t


def verify(word, args):
    evidence = DATA / "coverage/evidence"
    field, = [r for r in read_rows(evidence / "field-highways.csv") if r["rule"] == word]
    p, dx, dy = (int(field[k]) for k in ("period", "dx", "dy"))
    folder = DATA / ("period-" + str(p))
    cert = json.loads((folder / "certificate.json").read_text())
    for name, expected in cert["sha256"].items():
        assert sha(folder / name) == expected
    assert cert["golly"]["rule"] == word and set(cert["rules"]) == {word, word*2}
    report, = read_rows(folder / "mcnamara-recheck.csv")
    assert report["rule"] == word.translate(MIRROR)
    assert [int(report[k]) for k in ("period", "dx", "dy", "onset")] == [p, -dx, -dy, int(field["path"])]
    live = {r["number"]: r for r in json.loads((folder / "live.json").read_text())}
    atlas = {r["rule"]: r for r in read_rows(DATA / "highways.csv")}
    proofs = {r["rule"]: r for r in json.loads((DATA / "proof-records.json").read_text())}
    cycles = {}
    for w, r in cert["rules"].items():
        f = DATA / "traces" / (w + ".csv")
        assert sha(f) == r["trace_sha256"] == proofs[w]["trace_sha256"]
        assert r["certified_from"] == proofs[w]["certified_from"] == int(field["detected"])
        assert int(atlas[w]["volunteer_number"]) == number(w) and live[number(w)]["id"] == 0
        for k, name in (("path_onset", "path"), ("pose_onset", "pose"), ("full_onset", "full"),
                        ("dx", "dx"), ("dy", "dy")):
            assert r[k] == int(atlas[w][k])
            if w == word:
                assert r[k] == int(field[name])
        assert r["period"] == p == int(atlas[w]["least_period"])
        cycles[w] = check_start(w, r, read_trace(w), f, args.replay)
    a, b = read_trace(word), read_trace(word*2)
    assert (DATA / "traces" / (word + ".csv")).read_bytes() == (DATA / "single-right" / ("field-" + word + ".csv")).read_bytes()
    assert all(u[:3] == v[:3] and u[3] == v[3] % 8 for u, v in zip(a, b))
    assert sum(u != v for u, v in zip(a, b)) == cert["read_differences"]
    t = cycles[word]
    assert cycles[word*2] == t
    shape = edge_pattern(t)
    assert draw_id(shape) == cert["drawing"] and digest(shape_word(t)) == cert["traversal"]
    assert len(shape[2]) == cert["edges_per_repeat"] and list(shape[:2]) == cert["spatial_repeat"]
    prefix, witness = required_opening([(x, y) for x, y, h, c in a], t, dx, dy)
    assert requirements(t, word) == (prefix, cert["signed_histogram"])
    assert prefix == cert["opening"] and witness == cert["witness"] and possible(prefix) == [word, word*2]
    visits = witness["copy_phase_turn"]
    assert {k for k, i, turn in visits} == {0, 1, 2}
    for count, (k, i, turn) in enumerate(visits):
        x, y, h, c = a[i]
        assert [x + k*dx, y + k*dy] == witness["site"]
        assert c == count % 8 and b[i][3] == count % 16 and turn == word[c]
    if p == 996:
        prior_records(folder, t, prefix, args)
    local_walk(folder, cert, args.forward)
    print(word, "and its double verified,", len(prefix), "departures from", witness["site"])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, help="replay.cpp executable")
    parser.add_argument("--forward", type=Path, help="check_eight_forward.c executable")
    parser.add_argument("--numbered", type=Path, help="shape_replay.cpp for the 41 comparison candidates")
    parser.add_argument("--word", choices=WORDS, help="restrict the check to one pair")
    options = parser.parse_args()
    for item in [options.word] if options.word else WORDS:
        verify(item, options)
