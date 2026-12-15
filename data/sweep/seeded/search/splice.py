"""Recombine diagonal lines of already checked paths."""

from pathlib import Path
from functools import lru_cache
from collections import defaultdict, Counter
import csv

X, Y = (0, 1, 0, -1), (1, 0, -1, 0)


def rows(p):
    with p.open() as inp:
        return list(csv.DictReader(inp))


import sys


def trace(s, h=0):
    x = y = 0
    states = [(x, y, h)]
    for c in s:
        h = (h + (1 if c == "R" else -1)) % 4
        x += X[h]
        y += Y[h]
        states.append((x, y, h))
    return states


def prepare(s):
    for h in range(4):
        a = trace(s, h)
        if a[-1][:2] != (-2, 2):
            continue
        low = min(x + y for x, y, h in a)
        for i, (x, y, g) in enumerate(a[:-1]):
            if x + y == low:
                yield s[i:] + s[:i], g
        return
    raise ValueError("Expected diagonal drift 2")


def lines(s, h):
    a = trace(s, h)
    exits = defaultdict(list)
    arrivals = defaultdict(list)
    for (x, y, d), (p, q, g) in zip(a, a[1:]):
        exits[min(x + y, p + q)].append((x, g))
        arrivals[x + y].append((x, d, g))
    start = 0
    lower = -1
    for k in range(len(arrivals)):
        row = tuple((x - start, d, g) for x, d, g in arrivals[k])
        if k in exits:
            edge = exits[k]
            anchor = edge[0][0]
            signature = tuple((x - anchor, g) for x, g in edge)
        else:
            signature = -2
            anchor = start
        yield lower, signature, anchor - start, row
        lower = signature
        start = anchor


def graph(table, mode):
    links = defaultdict(dict)
    for r in table:
        if r["required"] != "9":
            continue
        for j, (s, h) in enumerate(prepare(r["turns"])):
            for k, (low, high, delta, row) in enumerate(lines(s, h)):
                links[low].setdefault((high, delta, row), (r["source"], j, k))
            if mode == 1:
                break
    return links


def stats(g):
    trail = []

    @lru_cache(None)
    def count(i):
        if i in trail:
            raise ValueError("Cycle length " + str(len(trail) - trail.index(i)))
        if i == -2:
            return 1
        trail.append(i)
        n = sum(count(j) for j, c, row in g[i])
        trail.pop()
        return n

    print(
        len(g) - 1,
        "interfaces,",
        sum(map(len, g.values())),
        "transitions,",
        count(-1),
        "chains",
    )
    return count(-1)
