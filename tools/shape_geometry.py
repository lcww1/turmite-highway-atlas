"""Compare chronological square-lattice paths and the undirected edges they draw."""
from math import gcd

MIRROR = str.maketrans("LR", "RL")
DELTAS = ((0, 1), (1, 0), (0, -1), (-1, 0))


def primitive(turns):
    if not turns or set(turns) - {"L", "R"}:
        raise ValueError("Expected a nonempty L/R turn sequence")
    return turns[:(turns + turns).index(turns, 1)]


def least_rotation(s):
    """Lexicographically first cyclic shift, in linear time."""
    doubled = s + s
    n = len(s)
    i, j, offset = 0, 1, 0
    while i < n and j < n and offset < n:
        left, right = doubled[i + offset], doubled[j + offset]
        if left == right:
            offset += 1
            continue
        if left > right:
            i += offset + 1
            if i <= j:
                i = j + 1
        else:
            j += offset + 1
            if j <= i:
                j = i + 1
        offset = 0
    start = min(i, j)
    return doubled[start:start + n]


def shape_word(turns):
    cycle = primitive(turns)
    return min(least_rotation(cycle), least_rotation(cycle.translate(MIRROR)))


def vertices(turns):
    x = y = heading = 0
    path = [(x, y)]
    for turn in turns:
        heading = (heading + (1 if turn == "R" else -1)) % 4
        dx, dy = DELTAS[heading]
        x += dx
        y += dy
        path.append((x, y))
    if heading or path[-1] == (0, 0):
        raise ValueError("Expected a translating cycle with conserved heading")
    return path


def edge_pattern(turns):
    """All undirected unit edges of the infinite periodic path, up to grid isometry.

    Reduce to the shortest translation along the strip, independently of speed.
    Multiplicities and chronological order are discarded. The integer coordinates
    (u,v) form a unimodular basis. On the quotient by the period displacement,
    u spans the strip and v is taken modulo the displacement's lattice length.
    """
    path = vertices(turns)
    dx, dy = path[-1]
    major, minor = sorted((abs(dx), abs(dy)), reverse=True)
    g = gcd(major, minor)
    a, b = major // g, minor // g
    # c*a + d*b = 1. Determinant of the coordinate change has magnitude one.
    c = pow(a, -1, b) if b > 1 else (1 if b == 0 else 0)
    d = (1 - c*a) // b if b else 0
    best = None
    for swap in (False, True):
        for sx in (-1, 1):
            for sy in (-1, 1):
                tx, ty = (dy, dx) if swap else (dx, dy)
                if (sx*tx, sy*ty) not in ((major, minor), (-major, -minor)):
                    continue
                pts = [(sx*y, sy*x) if swap else (sx*x, sy*y) for x,y in path]
                edges = set()
                for left, right in zip(pts, pts[1:]):
                    x, y = min(left, right)
                    edges.add((a*y - b*x, (c*x + d*y) % g, left[1] == right[1]))
                for period in range(1, g + 1):
                    if g % period == 0 and all((u, (v+period) % g, h) in edges for u,v,h in edges):
                        break
                edges = {(u, v % period, h) for u,v,h in edges}
                lo = min(u for u, v, horizontal in edges)
                for shift in range(period):
                    candidate = tuple(sorted((u-lo, (v+shift) % period, h) for u,v,h in edges))
                    if best is None or candidate < best:
                        best = candidate
    return (a*period, b*period, best)
