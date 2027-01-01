"""Reproduce the 100-billion campaign comparisons using only the published tables."""
from collections import Counter
from datetime import datetime
from pathlib import Path
from statistics import median
import csv
import json

DATA = Path(__file__).resolve().parents[1] / "data"
F = DATA / "frontier"
RUN = F / "hundred-billion"
B = 10**9


def rows(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def table(path):
    data = rows(path)
    result = {r["rule"]: r for r in data}
    assert len(result) == len(data)
    return result


def signals(outcomes, screen, hits):
    probes = rows(RUN / "signals.csv")
    checks = table(F / "replays.csv")
    tail = table(RUN / "recoveries.csv")
    assert len({(r["rule"], r["probe"], r["period"]) for r in probes}) == len(probes) == 1203
    assert len({r["rule"] for r in probes}) == 1166
    assert Counter(r["decision"] for r in probes) == {"accepted": 406, "rejected": 797}
    assert {r["rule"] for r in probes if r["decision"] == "accepted"} == hits
    assert sum(r["checked_end"] != r["probe"] for r in probes) == 5
    rejected = {}
    for r in probes:
        w = r["rule"]
        step, end, p, dx, dy = (int(r[k]) for k in ("probe", "checked_end", "period", "dx", "dy"))
        assert 0 < p <= end <= step <= int(outcomes[w]["steps"]) and (dx or dy)
        if r["decision"] == "accepted":
            assert end == int(checks[w]["steps"]) and (step - end) % p == 0
            assert all(r[k] == checks[w][k] for k in ("period", "dx", "dy"))
            continue
        assert w not in hits and end == step
        x, y, u, v, a, b = (int(r[k]) for k in (
            "ray_origin_x", "ray_origin_y", "prior_x", "prior_y", "prior_colour", "translated_colour"))
        n = (u - x) // dx if dx else (v - y) // dy
        assert n >= 0 and (x + n * dx, y + n * dy) == (u, v) and 0 <= a < 16 and 0 <= b < 16 and a != b
        rejected[w, step, p] = (r, n)
    assert len(tail) == 212 and Counter(int(r["period"]) for r in tail.values()) == {
        0: 6, 4: 176, 12: 3, 16: 26, 32: 1
    }
    depths = []
    for w, r in tail.items():
        q = outcomes[w]
        assert q["source"] == "sparse" and w not in hits and screen[w]["gpu_steps"] == r["edge_moves"]
        assert r["heading"] == q["d"] and all(r[k] == q[k] for k in (
            "steps", "x", "y", "nonzero", "period", "dx", "dy"))
        p = int(r["period"])
        if p:
            s, n = rejected[w, 100 * B, p]
            assert r["result"] == "translated future ray differs" and n == int(r["repeats_to_prior"])
            assert all(s[k] == r[k] for k in s.keys() & r.keys())
            for axis in "xy":
                assert int(r["prior_" + axis]) + int(r["d" + axis]) == int(r["translated_" + axis])
            depths.append(n)
        else:
            assert r["result"] == "no signal"
    print("Rejected probes, period 4, summed probe endpoints", len(rejected),
          sum(p == 4 for _, _, p in rejected), sum(step for _, step, _ in rejected))
    print("Final 212, mismatches and min/median/max ray offsets", len(depths), min(depths), median(depths), max(depths))
    assert sum(int(screen[w]["nonzero_10B"]) >= 10**8 for w in tail) == 208


def report():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    out = table(F / "hundred-billion.csv")
    screen = table(RUN / "screen.csv")
    ten = table(F / "ten-billion.csv")
    one = table(F / "endpoints.csv")
    members = table(DATA / "shape-members.csv")
    atlas = table(DATA / "highways.csv")
    ledger = table(DATA / "coverage/rules.csv")
    hits = {w for w, r in out.items() if r["outcome"] == "conditional highway"}
    assert set(out) == screen.keys() == {w for w, r in ten.items() if r["outcome"] == "finite_only"}
    assert len(hits) == 406
    before = members.keys() - hits
    assert len(before) == 4880
    assert set(members) == set(atlas)
    assert sum(int(r["least_period"]) for r in rows(F / "records.csv")) == 1039190
    assert sum(int(r["ray_cells_tested"]) for r in rows(F / "entries.csv")) == 4136812

    def ids(ws, key="shape_id"):
        return {members[w][key] for w in ws}

    drawings, orders = ids(before), ids(before, "traversal_id")
    def gains(ws):
        return ids(ws) - drawings, ids(ws, "traversal_id") - orders

    sparse = {w for w, r in out.items() if r["source"] == "sparse"}
    recovered = hits & sparse
    d, t = gains(hits)
    print("Highways, drawings, orders added", len(hits), len(d), len(t))
    print("Sparse CPU subset, drawings and orders exclusive to it", len(recovered),
          len(d - gains(hits - recovered)[0]), len(t - gains(hits - recovered)[1]))
    print("Rules on new drawings, old drawings with new orders, old orders", Counter(
        (members[w]["shape_id"] in drawings, members[w]["traversal_id"] in orders) for w in hits))
    print("New orders on existing drawings", len(gains({w for w in hits if members[w]["shape_id"] in drawings})[1]))
    print("Rules per added drawing", Counter(v for k, v in Counter(members[w]["shape_id"] for w in hits).items() if k in d))
    periods = {int(atlas[w]["least_period"]) for w in hits}
    print("Least periods, previously absent, range", len(periods),
          len(periods - {int(atlas[w]["least_period"]) for w in before}), min(periods), max(periods))
    gaps = []
    directions = Counter()
    for w in hits:
        r = atlas[w]
        a, b, c, p, dx, dy = (int(r[k]) for k in ("path_onset", "pose_onset", "full_onset", "least_period", "dx", "dy"))
        assert b == a + 1 and c >= b
        gaps.append((c - b, p, w))
        directions["axial" if not dx * dy else "diagonal" if abs(dx) == abs(dy) else "oblique"] += 1
    print("Drift", directions, "colour delays, over one period, maximum", sum(g > 0 for g, _, _ in gaps),
          sum(g > p for g, p, _ in gaps), max(gaps))
    seen = drawings.copy()
    for hi in range(20, 101, 10):
        selected = {w for w in hits if (hi - 10) * B < int(atlas[w]["full_onset"]) <= hi * B}
        print("Through", hi, "billion, interval hits and first drawings", len(selected), len(ids(selected) - seen))
        seen.update(ids(selected))
    assert seen == drawings | d
    totals = [sum(int(x[field]) for x in data.values()) for data, field in (
        (ten, "physical_steps"), (out, "steps"), (screen, "gpu_steps"))]
    print("Sum of last recorded steps at 10B, 100B and GPU stops at 100B", *totals)
    for name, a, b in [("highway", 384, 406), ("drawing", 124, len(d)), ("order", 329, len(t))]:
        print(name, "endpoint moves per result at 10B, 100B, ratio", round(totals[0]/a),
              round(totals[1]/b), round(totals[1]*a/totals[0]/b, 3))
    for lo, hi in zip([0, 10**6, 10**7, 10**8], [10**6, 10**7, 10**8, 10**11]):
        group = {w for w in screen if lo <= int(screen[w]["nonzero_10B"]) < hi}
        print("Support from", lo, "rules, highways, added drawings represented, sparse",
              len(group), len(group & hits), len(gains(group & hits)[0]), len(group & sparse))
    dense = {w for w in ten if int(one[w]["nonzero"]) >= 10**7}
    assert len(dense) == 467 and dense <= sparse - hits
    open_rules = {w for w in out if ledger[w]["status"] == "finite"}
    print("Open at release by 100B nonzero bands", Counter(
        sum(int(out[w]["nonzero"]) >= n for n in (10**7, 10**8, 10**9)) for w in open_rules))
    run = json.loads((RUN / "run.json").read_text())
    start, gpu, sparse_end, stop = [datetime.fromisoformat(run[k]) for k in (
        "metal_start", "metal_finish", "sparse_finish", "campaign_finish")]
    assert start < gpu < sparse_end < stop and run["batches"] == len({q["batch"] for q in screen.values()})
    print("Elapsed, GPU interval, after GPU, after sparse in hours",
          *[round(delta.total_seconds()/3600, 3) for delta in (stop-start, gpu-start, stop-gpu, stop-sparse_end)])
    signals(out, screen, hits)


if __name__ == "__main__":
    report()
