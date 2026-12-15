from pathlib import Path
from grow import grow
import json


def store(g):
    ids = {v: j for j, v in enumerate(g)}
    ids[-2] = -1
    edges = []
    verts = [None if v == -1 else v for v in g]
    for i, ad in g.items():
        for j, d, r in ad:
            edges.append([ids[i], ids[j], d, r])
    Path("graph.json").write_text(
        json.dumps([verts, edges], separators=(",", ":")) + "\n"
    )
    for i in g:
        for j, d, row in g[i]:
            assert (i == -1) or (row[0][1] < 2 and row[-1][2] >= 2)
            assert all((a[2] < 2) == (b[1] >= 2) for a, b in zip(row, row[1:]))
    print(g[-1])


if __name__ == "__main__":
    store(grow(2))
