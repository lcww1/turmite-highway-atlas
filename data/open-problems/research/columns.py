"""Independent blank replay for the LLRRL column count and initial values."""
from collections import Counter

grid = Counter()
x = y = d = peak = rights = 0
print("m,moves,rights,origin_reads,smallest_completed_deficit")
for t in range(1, 1_000_001):
    right = grid[x,y] % 5 in (2, 3)
    grid[x,y] += 1
    rights += right
    d = (d + (1 if right else -1)) % 4
    x += (0, 1, 0, -1)[d]
    y += (1, 0, -1, 0)[d]
    fx = x + int(d in (2, 3))
    fy = y + int(d in (1, 2))
    m = max(abs(fx), abs(fy))
    if m <= peak:
        continue
    peak = m
    if m < 3:
        continue
    if m == 3 and (t, rights, grid[0,0]) != (263, 93, 35):
        raise ValueError("initial record")
    if rights < 19*m or t < 42*m:
        raise ValueError("record bound")
    minimum = t
    for normal, level in enumerate((fx, fy, -fx, -fy)):
        if level != m:
            continue
        rotated = {(a,b): v for (i,j), v in grid.items()
                   for a,b in [((i,j), (j,-i), (-i,-j), (-j,i))[normal]]}
        for cut in range(2, m):
            col = cut-1+int(normal >= 2)
            line = {b:v for (a,b),v in rotated.items() if a == col}
            if not any(v >= 8 and max(line.get(b+1,0), line.get(b-1,0)) >= 5
                       for b,v in line.items()):
                raise ValueError((t, normal, cut, "adjacent pair"))
            c = sum(2*(v//5)+max(0,v%5-2) for v in line.values())
            total = sum(line.values())
            deficit = total-2*c
            if c%2 != 1 or total%2 or deficit < 4:
                raise ValueError((t, normal, cut, "column"))
            minimum = min(minimum, deficit)
    print(m,t,rights,grid[0,0],minimum,sep=",")
if peak < 13:
    raise ValueError("missing records")
