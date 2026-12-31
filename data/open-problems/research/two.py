"""Check that one exceptional trip cannot suffice. See two.md and seams.py."""
from collections import defaultdict
from functools import lru_cache
from itertools import product

from seams import geometry

SOURCE, SEND, RECEIVE = 1, 2, 4
OPEN, OVERFLOW = 8, 16


def relations(corner, limit):
    ports, edges, jumps = geometry(corner)
    counts = {v: len(edges) + i for i, v in enumerate(sorted(ports.keys() & set('HJF')))}
    rows = [set() for _ in range(24)]

    @lru_cache(200000)
    def segment(state, v, i):
        # End just before an inward scan, a handoff or the next record.
        a = list(state)
        for _ in range(100):
            if i == len(ports[v]):
                if v in 'LRC':
                    return v, tuple(a)
                if v in counts:
                    a[counts[v]] += 1
                    if a[counts[v]] == 3:
                        return 'open', ()
                i = 0
            edge, other, after = jumps[v, i]
            old = a[edge]
            a[edge] = (old + 1) % 5
            if old in (2, 3):
                v, i = other, after
            else:
                i += 1
        raise RuntimeError('internal scan cap')

    def inactive(state, odd, flags, left, right):
        rows[flags].add((left, right))
        # Each label starts with a single digit for colour and mark.
        if len(left) <= limit:
            visit(state, odd, flags, left + '>', right, 'L', 0)
        if len(right) <= limit:
            visit(state, odd, flags, left, right + '<', 'R', 0)
        if not flags & RECEIVE:
            visit(state, not odd, flags | RECEIVE, left, right, 'C', 0)

    def visit(state, odd, flags, left, right, v, i):
        for _ in range(100):
            out, state = segment(state, v, i)
            if out == 'C':
                # One arbitrary transfer. Both ends toggle hidden parity.
                if not flags & SEND:
                    inactive(state, not odd, flags | SEND, left, right)
                if odd:
                    return
                v, i = 'C', 0
                continue
            if out == 'open':
                rows[OPEN + flags].add((left, right))
            elif len(left if out == 'L' else right) > limit:
                rows[OVERFLOW + flags].add((left, right))
            elif out == 'L':
                inactive(state, odd, flags, left + '<', right)
            else:
                inactive(state, odd, flags, left, right + '>')
            return
        raise RuntimeError('hidden block cap')

    middle = list(product(range(3), range(5))) if corner else [(0, 0)]
    for p, q, a, b in product(range(3), range(3), range(5), range(5)):
        for t, f in middle:
            inside = dict(L=b, R=a, G=f)
            outside = dict(L=p, R=q, G=t)
            state = tuple(inside[v] if w == 'C' else outside[v] for v, w in edges)
            state += (0,) * len(counts)
            odd = sum(x == 3 for x in inside.values()) % 2
            left, right = str(p + 3 * (b == 3)), str(q + 3 * (a == 3))
            if f == 3:
                if t == 2:
                    visit(state, odd, SOURCE, left, right, 'G', ports['G'].index('J'))
            else:
                inactive(state, odd, 0, left, right)
                if p == 2:
                    flipped = str(p + 3 * (b != 3))
                    visit(state, odd, SOURCE, flipped, right, 'L', ports['L'].index('H'))
    segment.cache_clear()
    return rows


def compatible(limit):
    ordinary = relations(False, limit)
    print(limit, 'ordinary', *map(len, ordinary), flush=True)
    corner = relations(True, limit)
    print(limit, 'corner', *map(len, corner), flush=True)
    edges = [defaultdict(set) for _ in range(8)]
    targets = defaultdict(set)
    for i, (a, b) in enumerate(zip(ordinary, corner)):
        for left, right in a | b:
            if i < 8:
                edges[i][left].add(right)
            else:
                targets[right, i % 8].add(left)
    # Search back from each terminal right label. Flags are single-use.
    choices = [[j for j in range(8) if not j & k] for k in range(8)]
    for key, goals in targets.items():
        queue = [key]
        seen = {key}
        for u, k in queue:
            if k in (SOURCE, SOURCE | SEND | RECEIVE) and u in goals:
                return True
            for j in choices[k]:
                for v in edges[j].get(u, ()):
                    z = v, k | j
                    if z not in seen:
                        seen.add(z)
                        queue.append(z)
    return False


if __name__ == '__main__':
    if not compatible(8):
        raise ValueError('missing control')
    print('Control admits a closing terminal at limit 8.', flush=True)
    if compatible(10):
        raise ValueError('closing terminal')
    print('No closing terminal at limit 10.')
