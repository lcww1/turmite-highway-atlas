"""Quick checks of the fresh-cut table, the arithmetic and a blank trajectory."""
import csv
from pathlib import Path


def require(test, context):
    if not test:
        raise ValueError(context)


here = Path(__file__).resolve().parent
with (here / "fresh.csv").open() as f:
    rows = [list(map(int, row)) for row in list(csv.reader(f))[1:]]
require([r[0] for r in rows] == list(range(1, 26)), "25 levels")
heights = [max(r[5] for r in rows[:i]) for i in range(1, 26)]
require(heights == [0]*2 + [1]*5 + [2]*9 + [3]*9, heights)
for k, trials, returns, stored, steps, depth, span in rows:
    require(trials >= returns > 0 and (stored == 0) == (k == 25), k)
factor = 4*len(heights)+2
loss = 4*sum(h+1 for h in heights)+1
require((factor, loss) == (102, 301), (factor, loss))

# Record the first visits of the face radius and all four signed face coordinates.
grid = {}
x = y = d = 0
records = [[0] for _ in range(5)]
for t in range(1, 1_000_001):
    c = grid.get((x, y), 0)
    grid[x, y] = (c+1) % 5
    d = (d + (1 if c in (2,3) else -1)) % 4
    x += (0,1,0,-1)[d]
    y += (1,0,-1,0)[d]
    if c not in (2,3):
        continue
    fx = x + int(d in (2,3))
    fy = y + int(d in (1,2))
    for table, value in zip(records, (max(abs(fx),abs(fy)), fx, fy, -fx, -fy)):
        if value == len(table):
            table.append(t)

require(records[0][3:7] == [263, 533, 1151, 2757], records[0])
require(records[0][6] >= factor*6+loss, "absorb the loss")
pairs = 0
for axis, table in enumerate(records):
    for m in range(1, len(table)):
        if axis == 0 and m >= 4:
            require(table[m] >= factor*m, m)
        for n in range(m+1, len(table)):
            r = n-m
            exits = sum(max(0, r-h-1) for h in heights)
            require(table[n]-table[m] >= 2*r + 4*exits - 1, (axis,m,n))
            pairs += 1
print(len(rows), "levels,", pairs, "record intervals, coefficient", factor, "loss", loss)
