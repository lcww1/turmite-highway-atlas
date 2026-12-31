"""Independent modulo-colour replay and translated-ray certificate checks."""
from pathlib import Path
import csv


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def schedule(a, b, c):
    # Each entry gives the number of left turns after one right turn.
    gaps = (0, 0, 1, 2, 8, 4, 32, 32, 2, 4*a+8, 4*a+2, 2, 8, 4*b+4,
            4*b, 32, 1, 8, 2, 1, 36, 4*c, 4*c, 1, 34, 32, 0, 1, 36)
    return ''.join('R' + 'L'*g for g in gaps)


def check(rule, clock, order, phase):
    m = len(rule)
    require(set(rule) == {'L', 'R'} and all(rule != rule[:q]*(m//q)
            for q in range(1, m) if m % q == 0), 'primitive spelling')
    require(rule[:63] == ('L'*9+'RL')*5 + 'L'*8, 'forced prefix')
    a, b, c = phase
    require(0 <= a <= 6 and 0 <= b <= 7 and 0 <= c <= 9, 'split')
    idx = 80*a + 10*b + c
    require(min(idx, 559-idx) == order, 'wrong label')
    block = schedule(a, b, c) + schedule(6-a, 7-b, 9-c)
    require(len(block) == 812 and block not in (block+block)[1:-1], 'least lag')

    grid = {}
    p, h = 0j, 1j
    turn = {'R': -1j, 'L': 1j}
    for _ in range(clock):
        old = grid.get(p, 0)
        grid[p] = (old + 1) % m
        h *= turn[rule[old]]
        p += h
    initial, incoming, before = p, h, grid.copy()
    cells = set()
    for action in block:
        cells.add(p)
        old = grid.get(p, 0)
        require(rule[old] == action, 'turn schedule')
        grid[p] = (old + 1) % m
        h *= turn[action]
        p += h
    shift = p - initial
    require(h == incoming and shift == (2+2j)*incoming, 'translation')
    # Beyond this projection both grids vanish. Coordinates are integral
    # and small enough that integer complex arithmetic here is exact.
    def dot(z):
        return z.real*shift.real + z.imag*shift.imag
    limit = max(map(dot, grid))
    for start in cells:
        q = start
        while dot(q) <= limit:
            require(before.get(q, 0) == grid.get(q + shift, 0), 'translated ray')
            q += shift


def run():
    here = Path(__file__).resolve().parent
    with (here.parent / 'fixed11.csv').open() as f:
        base = list(csv.DictReader(f))
    with (here / 'replacements.csv').open() as f:
        edits = {(int(r['length']), int(r['order'])): r for r in csv.DictReader(f)}
    short = {}
    with (here / 'shorter.csv').open() as f:
        for r in csv.DictReader(f):
            m, i = int(r['length']), int(r['order'])
            if (m, i) in short:
                require((m, i) == (178, 206) and len(r['rule']) == 178, 'extra phase')
                check(r['rule'], int(r['time']), i, tuple(int(r[k]) for k in 'abc'))
                print('Second 178-letter approach to order 206 passed')
            else:
                short[m, i] = r
    for m in range(173, 192):
        witnesses = set()
        for i in range(280):
            if (m, i) == (173, 226):
                continue
            r = base[i]
            w, t = r['rule'], int(r['time'])
            if (m, i) in short:
                r = short[m, i]
                w, t = r['rule'], int(r['time'])
            elif (m, i) in edits:
                e = edits[m, i]
                w, t = (w*4)[:int(e['keep'])] + e['suffix'], int(e['time'])
            else:
                w = (w*4)[:min(m, int(r['peak']))]
                pad = m-len(w)
                w += 'L'*pad
                if pad and w in (w+w)[1:-1]:
                    w = w[:-1] + 'R'
            require(len(w) == m, (m, i))
            check(w, t, i, tuple(int(r[k]) for k in 'abc'))
            witnesses.add(w)
        total = 279 if m == 173 else 280
        require(len(witnesses) == total, 'rule collision')
        print(f'Length {m} passed {total} ray checks')


if __name__ == '__main__':
    run()
