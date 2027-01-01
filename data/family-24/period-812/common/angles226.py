"""Emit inputs for angles226.cpp or check the saved tables with --check."""
import csv
from collections import Counter
from pathlib import Path
from itertools import product
import sys
import rays

HERE = Path(__file__).resolve().parent


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def blocks():
    result = []
    for i in range(560):
        a, b, c = i // 80, i // 10 % 8, i % 10
        u = rays.schedule(a, b, c) + rays.schedule(6-a, 7-b, 9-c)
        require(len(u) == 812 and u.startswith("RRRLRLLR"), i)
        require(u not in (u+u)[1:-1], i)
        result.append(u)
    orbits = {}
    for i, u in enumerate(result):
        key = min(u[j:]+u[:j] for j in range(812))
        orbits.setdefault(key, set()).add(i)
    require(len(orbits) == 280 and all(t == {min(t),559-min(t)}
                                      for t in orbits.values()), "orbits")
    return result


def seeds():
    with (HERE / "shorter.csv").open() as f:
        sources = {int(r["length"]):r["rule"] for r in csv.DictReader(f) if r["order"] == "226"}
    seen = set()
    out = {}
    for k, w in sorted(sources.items()):
        if w[:148] in seen:
            continue
        require(all(w[:148-p] != w[p:148] for p in range(1,165) if 165%p == 0),
                "a proper period survives the prefix")
        seen.add(w[:148])
        out[k] = w
    require(list(out) == [166,167,168,170,177], "source prefixes")
    return out


def verify_control(rule, start, block):
    grid = Counter()
    z, h = 0j, 1j
    for j in range(start+812):
        c = rule[grid[z] % len(rule)]
        if j >= start:
            require(c == block[j-start], "control turn")
        grid[z] += 1
        h *= 1j if c == "L" else -1j
        z += h


def check(target):
    split = target.index("R"+"L"*24+"R"+"L"*24+"R")+51
    rotated = target[split:]+target[:split]
    source = seeds()
    records = iter((HERE / "angles226.txt").read_text().splitlines())
    totals = Counter()
    labels = Counter()
    for k,w in source.items():
        event, word, start = next(records).split()
        require((event,word) == ("block",w), "positive control")
        verify_control(w,int(start),rotated)
        control = next(records).split()
        require(control == [str(k), w, "1", "0", "0", "0", "0", str(int(start)+812)], k)
        c = Counter()
        for a,b in product("LR",repeat=2):
            row = next(records).split()
            require(row[:2] == [str(k), w[:148]+a+b], "query")
            matches, live, short, other, guard, steps = map(int,row[2:8])
            require(matches == guard == 0 and live+short+other == 32768, "coverage")
            census = {int(s.split(":")[0]): int(s.split(":")[1]) for s in row[8:]}
            require(sum(census.values()) == other and 226 not in census, "counts")
            require(all(0 <= i < 280 for i in census), "outside dictionary")
            c.update(live=live, lag564=short, lag812=other, steps=steps)
            labels.update(census)
        totals.update(c)
        print(k, c["live"], c["lag564"], c["lag812"], c["steps"])
    require(next(records,None) is None, "extra lines")
    require(totals["live"] == 524819 and totals["lag564"] == 377 and
            totals["lag812"] == 130164, "published totals")
    print(len(labels), "orders among", sum(labels.values()), "lag-812 outcomes")
    print(labels.most_common(5))


if __name__ == "__main__":
    table = blocks()
    if sys.argv[1:] == ["--check"]:
        check(table[226])
    else:
        for block in table:
            print(block)
        for k,w in seeds().items():
            print(k,k,w)
            for a,b in product("LR",repeat=2):
                print(k,165,w[:148]+a+b)
