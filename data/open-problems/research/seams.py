"""Finite check of a depth-three retreat for the blank LLRRL walk.

A boundary word records changes of half-face at a noncorner of level m-1.
An unfinished transmission (the seventh) is a terminal event at the sender.
No deadline on the physical walk is used.
"""
from collections import defaultdict, deque
from functools import lru_cache
from itertools import product

LIMIT = 6
# Counterclockwise, beginning at SE. The first port varies by vertex.
D = [(1, -1), (1, 1), (-1, 1), (-1, -1)]


def geometry(corner):
    # Representative coordinates for m-1 = 5. Translate along a side,
    # or move a corner as a unit. All four rotations preserve scan order.
    if corner:
        vertices = dict(L=(3, 5), H=(4, 6), G=(5, 5), J=(6, 4),
                        R=(5, 3), C=(4, 4), F=(6, 6))
        first = dict(L=0, H=3, G=2, J=2, R=1, C=0, F=3)
    else:
        vertices = dict(L=(-1, 5), H=(0, 6), R=(1, 5), C=(0, 4))
        first = dict(L=0, H=3, R=2, C=1)
    at = {p: v for v, p in vertices.items()}
    ports = {}
    for v, (x, y) in vertices.items():
        ports[v] = []
        for k in range(4):
            dx, dy = D[(first[v] + k) % 4]
            if (x + dx, y + dy) in at:
                if len(ports[v]) != k:
                    raise ValueError('omitted ports must be consecutive and last')
                ports[v].append(at[x + dx, y + dy])
    edges = [(v, w) for v in 'LRG' if v in ports for w in ports[v]]
    numbers = {frozenset(key): i for i, key in enumerate(edges)}
    jumps = {}
    for v, order in ports.items():
        for i, w in enumerate(order):
            jumps[v, i] = numbers[frozenset((v, w))], w, ports[w].index(v) + 1
    return ports, edges, jumps


def relations(corner, use_marks=True):
    ports, edges, jumps = geometry(corner)
    # Each item contains the current colours followed by outward scan
    # counts at H, J and F where present. C's inward block is treated
    # separately using the parity of its outward marks at the start.
    counter = {v: len(edges) + k for k, v in enumerate(sorted(set(ports) & set('HJF')))}
    tables = [set() for _ in range(6)]

    longest = 0

    @lru_cache(maxsize=40000)
    def visit(state, vertex, index, blocked):
        nonlocal longest
        s = list(state)
        seen = set()
        while True:
            key = vertex, index, tuple(s)
            if key in seen:
                raise RuntimeError('internal cycle')
            seen.add(key)
            longest = max(longest, len(seen))
            if index == len(ports[vertex]):
                if vertex in ('L', 'R'):
                    return vertex, tuple(s)
                if vertex == 'C':
                    if use_marks and blocked:
                        return 'stop', ()
                    # Allow arbitrarily many traversals of this inward block.
                elif vertex in counter:
                    j = counter[vertex]
                    s[j] += 1
                    if s[j] == 3:
                        return 'open', ()
                index = 0
            e, other, after = jumps[vertex, index]
            colour = s[e]
            s[e] = (colour + 1) % 5
            if colour in (2, 3):
                vertex, index = other, after
            else:
                index += 1

    def grow(state, side, index, blocked, source, left, right):
        # Side None is an inactive tile, ready to receive its next input.
        if side is not None:
            out, state = visit(state, side, index, blocked)
            if out == 'stop':
                return
            if out == 'open':
                tables[2 + source].add((left, right))
                return
            if len((left if out == 'L' else right)[1]) == LIMIT:
                tables[4 + source].add((left, right))
                return
            if out == 'L':
                left = left[0], left[1] + '<'
            else:
                right = right[0], right[1] + '>'
        tables[source].add((left, right))
        if len(left[1]) < LIMIT:
            grow(state, 'L', 0, blocked, source, (left[0], left[1] + '>'), right)
        if len(right[1]) < LIMIT:
            grow(state, 'R', 0, blocked, source, left, (right[0], right[1] + '<'))

    middle = list(product(range(3), range(5))) if corner else [(0, 0)]
    for p, q, a, b in product(range(3), range(3), range(5), range(5)):
        for t, f in middle:
            inward = dict(L=b, R=a, G=f)
            outward = dict(L=p, R=q, G=t)
            state = tuple(inward[v] if w == 'C' else outward[v] for v, w in edges)
            state += (0,) * len(counter)
            blocked = sum(colour == 3 for colour in inward.values()) % 2 == 1
            right = (q, a == 3), ''
            left = (p, b == 3), ''
            if f == 3:
                if t == 2:
                    grow(state, 'G', ports['G'].index('J'), blocked, 1, left, right)
            else:
                grow(state, None, 0, blocked, 0, left, right)
                if p == 2:
                    flipped = (p, b != 3), ''
                    grow(state, 'L', ports['L'].index('H'), blocked, 1, flipped, right)
    return tables, longest


def compatible(tables):
    # A directed edge stands for one tile. Count sources on the path,
    # ignoring shape restrictions, order of visits across different seams
    # and the number of tiles in the actual ring.
    adj = defaultdict(set)
    for n in (0, 1):
        for left, right in tables[n]:
            adj[left].add((right, n))

    @lru_cache(None)
    def paths(start, used):
        queue = deque([(start, used)])
        seen = set(queue)
        while queue:
            v, count = queue.popleft()
            for w, more in adj.get(v, ()):
                pair = w, count + more
                if pair[1] <= 1 and pair not in seen:
                    queue.append(pair)
                    seen.add(pair)
        return {v for v, count in seen if count == 1}

    for kind in (2, 3, 4, 5):
        for left, right in tables[kind]:
            if left in paths(right, kind % 2):
                return True
    return False


def test(use_marks):
    ordinary, p = relations(False, use_marks)
    corner, q = relations(True, use_marks)
    if use_marks:
        print('ordinary', *map(len, ordinary))
        print('corner', *map(len, corner))
        print('maximum internal iterations', max(p, q))
        if max(p, q) > 24:
            raise ValueError('recheck the numerical bound on visible work')
    return compatible([a | b for a, b in zip(ordinary, corner)])


if __name__ == '__main__':
    if test(True):
        raise ValueError('compatible terminal event')
    print('No closed walk with one source and one terminal event.')
    if not test(False):
        raise ValueError('unexpected outcome with the C mark constraint removed')
    print('Control without the C mark constraint admits a terminal event.')
