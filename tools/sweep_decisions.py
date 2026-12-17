"""Verify the prediction and switch explorers against the published data.

Run from the Highway Atlas. Optionally pass --field PATH to verify against
a checkout of lcww1/turmite-field-atlas that includes the decisions package.
This checks published evidence. It does not replace the Lean kernel or the
independent long trajectory replays.
"""
import argparse
import csv
import gzip
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data/sweep/decisions"


def rows(p):
    with (gzip.open(p, "rt") if p.suffix == ".gz" else p.open()) as f:
        return list(csv.DictReader(f))


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def arrays(name):
    result = {}
    for s in (DATA / name).read_text().splitlines():
        match = re.fullmatch(r"const (\w+)=(.*);", s)
        assert match
        result[match[1]] = json.loads(match[2])
    return result


def verify(field):
    manifest = {}
    for line in (DATA / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ")
        assert sha(DATA / name) == digest
        manifest[name] = digest
    assert set(manifest) | {"SHA256SUMS"} == {p.name for p in DATA.iterdir()}
    clocks = arrays("clocks.js")
    first, second = clocks["sweepClocks"]
    assert (len(first), len(second)) == (17710, 21895)
    assert clocks["sweepSeed"] == json.loads((DATA / "LLRLRRL-3-20.json").read_text())["cells"]
    assert len({(x, y) for x, y, c in clocks["sweepSeed"] if c > 0}) == 49
    assert clocks["sweepChecks"] == [
        list(map(int, row.values())) for row in rows(DATA / "seed-audit.csv")
    ]
    for i, ((a, b, d), r) in enumerate(zip(first, rows(DATA / "scores15.csv.gz"), strict=True)):
        assert int(r["x"]) == 98395 + i
        assert d == 3*a - 2*b == int(r["predicted_d"]) == int(r["observed_d"])
    assert Counter(d-a for a, b, d in first) == {786432: 15879, 983040: 1831}
    later = rows(DATA / "scores.csv.gz")
    preds = rows(DATA / "predictions.csv.gz")
    for i, ((a, b, d), r, p) in enumerate(zip(second, later, preds, strict=True)):
        assert int(p["x"]) == int(r["x"]) == 116105 + i
        assert d == int(r["d"]) and 3*a - 2*b == int(p["inherited"])
        assert int(p["d16"]) == a + 786432 and int(p["d20"]) == a + 983040
        assert (d-a in (786432, 983040)) == (int(r["x"]) < 135608)
    assert sum(3*a - 2*b == d for a, b, d in second) == 1
    assert second[135608-116105][2] == 2710090
    starts = {r["word"]: r for r in rows(DATA / "starts.csv")}
    edited = {r["word"]: r for r in rows(DATA / "edited-outcomes.csv")}
    assert len(starts) == 304 and sum(r["graph"] == "1" for r in starts.values()) == 259
    assert {w for w, r in starts.items() if r["result"] == "highway"} == set(edited)
    pairs = arrays("pairs.js")["sweepPairs"]
    assert len(pairs) == len(edited) == len({r[0] for r in pairs}) == 265
    assert Counter(r[1] for r in pairs) == dict(same=164, changed=95, expanding=5, open=1)
    supplementary = field_display(field) if field else {}
    for w, result, c, t, onset, new_word, stop, k, old, new, stage, x, y, extra in pairs:
        row = edited[w]
        assert (result, new_word, stage) == (row["outcome"], row["new_word"], row["stage"])
        assert [c, t, onset, stop, k, x, y] == [
            int(row[key]) for key in ("colour", "locked", "onset", "stop", "K", "x", "y")
        ]
        assert c >= k and [i for i in range(21) if w[i] != new_word[i]] == [c]
        assert bool(new) == (result in {"same", "changed"})
        for trace, key in [(old, "order"), (new, "new_order")]:
            if trace:
                heading, turns, dx, dy = trace
                canonical = min(turns[j:] + turns[:j] for j in range(len(turns)))
                assert hashlib.sha256(canonical.encode()).hexdigest() == row[key]
                u = v = 0
                for z in turns:
                    heading = (heading + (1 if z == "R" else -1)) % 4
                    u += (0, 1, 0, -1)[heading]
                    v += (1, 0, -1, 0)[heading]
                assert (u, v) == (dx, dy)
        if field:
            assert extra == supplementary.get(w)
    spans = rows(DATA / "timings.csv")
    assert sum(int(r["clock_ok"]) for r in spans) == 16751
    assert sum(int(r["intervals"]) for r in spans) == 23681
    proofs = rows(DATA / "checked.csv")
    assert [int(r["n"]) for r in proofs if r["joined"] == "1"] == [61, 38, 55, 48, 42]
    assert sum(int(r["replayed_parts"]) for r in proofs) == 508
    assert proofs[-1]["global_remaining"] == "566" and proofs[-1]["low_remaining"] == "26"
    if field:
        known = {p.name for p in field.rglob("*") if p.is_file() and
                 p.name in manifest and sha(p) == manifest[p.name]}
        assert set(manifest) - known == {"clocks.js", "pairs.js", "seed-audit.csv"}
        times = {int(r["x"]): int(r["t"]) for r in rows(field/"breaktest/output/walk.csv.gz")}
        for x, (a, b, d) in enumerate(first + second, 98395):
            for tick, duration in [(x, d), (x-49152, a), (x-73728, b)]:
                assert times[tick] - times[tick-1] == duration
    print("39,605 clock comparisons, 265 edits, 49 painted sites and five joined proofs checked.")


def field_display(field):
    return json.loads((field/"forks/output/display.json").read_text())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--field", type=Path)
    args = ap.parse_args()
    verify(args.field / "data/short-sweep/decisions" if args.field else None)
