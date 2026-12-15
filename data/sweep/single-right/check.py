#!/usr/bin/env python3
"""Verify onsets, primitive periods, turn skeletons and fresh-tail read constraints.

Run from the directory containing this file. To check a regenerated run, pass
an alternative output directory containing its all.csv and traces/.
"""
from collections import Counter
from pathlib import Path
import csv
import sys

if not __debug__:
    sys.exit("Run without -O so all checks are active")
here = Path(__file__).resolve().parent
out = Path(sys.argv[1]) if len(sys.argv) == 2 else here


def table(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def numbers(path):
    return [{k: int(v) for k, v in r.items()} for r in table(path)]


def itinerary(path):
    with path.open() as f:
        it = csv.reader(f)
        next(it)
        return [tuple(map(int, r)) for r in it]


def check(r):
    n, p, dx, dy = (r[k] for k in ("n", "period", "dx", "dy"))
    assert abs(dx) == abs(dy) == 2
    assert p == (56*n-52 if n < 65 else 80*n-68)
    path, pose, full = (r[k] for k in ("path", "pose", "full"))
    assert 0 < path < pose == path+1 <= full <= r["step"]
    ep = itinerary(out / "traces" / f"boundary-{n}.csv")
    tr = itinerary(out / "traces" / f"{n}.csv")
    assert len(ep) == full+p-path+2 and ep[0][0] == path-1
    assert tr == [(t-full, x, y, h, c) for t, x, y, h, c, _ in ep[-p-1:-1]]
    # Move by the outgoing heading. State reads precede colour changes.
    seen = {}
    for e, f in zip(ep, ep[1:]):
        t, x, y, h, c, rights = e
        assert 0 <= c < n and 0 <= h < 4
        if (x, y) in seen:
            assert c == seen[x, y]
        seen[x, y] = (c+1) % n
        right = c == n-2
        hh = (h+(1 if right else -1)) % 4
        assert f[:4] == (t+1, x+(0, 1, 0, -1)[hh], y+(1, 0, -1, 0)[hh], hh)
        assert f[-1] == rights+right
    for t, key in ((path, "path"), (full, "full")):
        assert ep[t-path+1][-1] == r[key+"_rights"]
        assert r["completed_rights"] - r[key+"_rights"] == r["at_most_to_"+key] >= 0
    for size, onset in ((2, path), (3, pose), (4, full)):
        # Witness a failure immediately before the first agreement. Later
        # agreements through full are explicit. The cycle continues by drift.
        bad = [e[0] for e, f in zip(ep, ep[p:])
               if (e[1]+dx, e[2]+dy, e[3], e[4])[:size] != f[1:size+1]]
        assert max(bad) + 1 == onset
    # At the translated cycle the ledger must have exactly this head state.
    j, i = divmod(r["step"]-full, p)
    _, x, y, h, c = tr[i]
    assert (x+j*dx, y+j*dy, h, c) == (r["x"], r["y"], r["h"], n-2)
    assert r["completed_rights"] == ep[full-path+1+i][-1]+j*(42 if n < 65 else 58)
    # Independent of the starting board. Far along a diagonal drift, prior
    # visits to this cell consist of all prior-cycle visits further along its
    # ray and those earlier in its own cycle. Initial colour there was zero.
    counts = Counter((x, y) for _, x, y, _, _ in tr)
    seen = Counter()
    for _, x, y, h, c in tr:
        prior = sum(k for (u, v), k in counts.items() if (u-x) % dx == 0
                    and (u-x)//dx > 0 and (v-y) == (u-x)//dx*dy)
        assert (prior+seen[x, y]) % n == c
        seen[x, y] += 1
    # A periodic direction sequence can only have minimal period dividing p.
    # Check that the turn sequence is primitive, an even stronger condition.
    is_right = [c == n-2 for _, _, _, _, c in tr]
    assert all(is_right[d:]+is_right[:d] != is_right for d in range(1, p) if p % d == 0)
    a = [i for i, b in enumerate(is_right) if b]
    # Delete only closed four-left loops between two consecutive rights.
    s = [(j-i-1) % 4 for i, j in zip(a, a[1:]+[a[0]+p])]
    assert len(s) == (42 if n < 65 else 58)
    assert len(s)+sum(s) == (68 if n < 65 else 92)
    return "".join(map(str, min(s[i:]+s[:i] for i in range(len(s)))))


rows = numbers(out / "all.csv")
assert [r["n"] for r in rows] == list(range(7, 66))
by_n = {r["n"]: r for r in rows}
ledger = numbers(here / "entrances.csv")
assert len(ledger) == len(rows)
for l, r in zip(ledger, rows):
    assert all(l[k] == r[k] for k in ("n", "step", "completed_rights", "x", "y", "period", "dx", "dy"))
    assert l["heading"] == r["h"]
known = table(here / "known.csv")
assert [int(r["n"]) for r in known] == [*range(7, 29), 65]
for k in known:
    assert all(int(x) == by_n[int(k["n"])][j] for j, x in k.items() if j != "reference")
queue = table(here / "queue.csv")
assert len({r["n"] for r in queue}) == len(queue) == 51
for k in queue:
    r = by_n[int(k["n"])]
    assert int(k["ledger_completed_rights"]) == r["completed_rights"]
    assert int(k["ledger_step"]) == r["step"] and int(k["predicted_period"]) == r["period"]
skeletons = Counter(check(r) for r in rows)
assert sorted(skeletons.values()) == [1, 58]
print("Ledger endpoints matched for 59 rows. External onset references matched for 23.")
for skeleton, count in skeletons.items():
    print(f"{count} rows with cyclic reduced left-run counts {skeleton}")
for label, group in [("all", rows), ("pending", [by_n[int(k["n"])] for k in queue]),
                     ("pilot", [by_n[int(k["n"])] for k in queue if k["calibration"] == "yes"])]:
    print(label, len(group), {j: sum(r[j] for r in group) for j in
          ("step", "completed_rights", "at_most_to_path", "at_most_to_full")})
for r in rows:
    if r["full"] - r["path"] > r["period"]:
        print("Path precedes full events by more than a period", r["n"], r["full"]-r["path"], r["period"])
print("All finite trace and consistency checks passed.")
