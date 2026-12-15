#!/usr/bin/env python3
"""Recover the exact post-pose read discrepancies from the finite traces."""
import csv
import sys
from pathlib import Path

if not __debug__:
    sys.exit("Run without -O so all checks are active")
root = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent
sites = []
summary = []
with (root / "all.csv").open() as f:
    rows = list(csv.DictReader(f))
for data in rows:
    r = {k: int(v) for k, v in data.items()}
    n, p, dx, dy, pose = (r[k] for k in ("n", "period", "dx", "dy", "pose"))
    with (root / "traces" / f"boundary-{n}.csv").open() as f:
        tr = list(csv.reader(f))
        ep = [tuple(map(int, line)) for line in tr[1:]]
    colours, bad = {}, {}
    for e, f in zip(ep, ep[p:]):
        t, x, y, h, a, _ = e
        if t < pose:
            continue
        b = f[4]
        assert f[:4] == (t+p, x+dx, y+dy, h)
        assert colours.setdefault((x, y), (a-b) % n) == (a-b) % n
        if a != b:
            assert n-2 not in (a, b)
            bad.setdefault((x, y), []).append((t, a, b))
    assert bad
    end = max(trace[-1][0] for trace in bad.values())
    assert end + 1 == r["full"]
    last = []
    for (x, y), visits in sorted(bad.items()):
        # From full onward none of these sites may be visited again, even
        # after further nonnegative translations of the supplied cycle.
        assert all((x-u) % dx or (x-u)//dx < 0 or y-v != (x-u)//dx*dy
                   for _, u, v, *_ in ep[-p-1:-1])
        t0, a0, b0 = visits[0]
        t1, a1, b1 = visits[-1]
        assert visits == [(t, (a0+i) % n, (b0+i) % n) for i, (t, _, _) in enumerate(visits)]
        budget = min((n-2-a0) % n, (n-2-b0) % n)
        assert len(visits) <= budget <= n-2
        sites.append((n, x, y, t0, t1, len(visits), a0, b0, a1, b1, budget))
        if t1 == end:
            last = [x, y, a1, b1]
    summary.append((n, pose, end+1, end+1-pose, p, *divmod(end-pose, p),
                    len(bad), sum(map(len, bad.values())), *last))

for name, heading, body in [
    ("mismatch-sites", "n x y first_visit last_visit visits initial_a initial_b final_a final_b left_budget", sites),
    ("mismatch-onsets", "n pose full lag period last_cycle last_phase affected_sites visits last_x last_y final_a final_b", summary),
]:
    target = root / f"{name}.csv"
    if target.exists():
        with target.open() as f:
            expected = list(csv.reader(f))
        assert expected[0] == heading.split()
        assert [tuple(map(int, line)) for line in expected[1:]] == body
        continue
    with target.open("x") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(heading.split())
        w.writerows(body)
print(f"{len(summary)} lengths, {len(sites)} affected sites, {sum(r[5] for r in sites)} mismatched pose-tail visits")
print("A final mismatch after the first pose cycle occurred at", [r[0] for r in summary if r[5] > 0])
