"""Reduce archived 1,024-step endings to a variable straight run and fixed turns."""
import json
from pathlib import Path
import sys

D = [(0, 1), (1, 0), (0, -1), (-1, 0)]
WORDS = ('LLRLRRLLLRLLLLLLLLLRL', 'LLRLRRLLLRLLLLRRLLLRR')


def check(b, label):
    if not b:
        raise ValueError(label)


def analyse(word, parity, row):
    s = bytes.fromhex(row['seq'])
    check(len(s) == 1024 and len(word) == 21, 'dimensions')
    front = bytes([7, 4, 4, 7])
    i = next(j for j, c in enumerate(s) if c != front[j % 4])
    check(i % 4 == 0 and i > 0, 'partial block')
    colors = {(x, y): c for x, y, c in row['first']}
    check(len(colors) == len(row['first']), 'duplicate site')
    x, y, h = row['approach']
    direction = 1 if word == WORDS[0] else -1
    check(D[h] == (direction, 0), 'orientation')
    check(''.join(word[c] for c in front) == 'LRRL', 'straight step')
    before, tail = set(), {}
    for t, c in enumerate(s):
        if t == i:
            start = x, y, h
        key = (x, y)
        check(colors[key] == c, 'old color')
        a = word[c % 21]
        if t < i:
            before.add(key)
        else:
            tail[key] = tail.get(key, '') + a
        colors[key] = 1 + c % 21
        h = (h + (1 if a == 'R' else -1)) % 4
        x += D[h][0]
        y += D[h][1]
    check((x, y, D[h]) == (0, 0, (direction, 0)), 'end pose')
    check(len(before) == i and before | set(tail) == set(colors), 'footprint')
    check((0, 0) not in colors, 'destination read')
    X, Y, H = start
    check(H == h, 'connector heading')
    # The entire infinite incoming two-row lane avoids the connector.
    check(all((x-X)*direction >= 0 or y not in (Y, Y+direction) for x, y in tail),
          'backwards overlap')
    masks = {p: [j for j in range(21)
                 if all(word[(j+k) % 21] == a for k, a in enumerate(seq))]
             for p, seq in tail.items()}
    check(all(masks.values()), 'impossible local turn string')
    print(word, parity, i//4, start, 1024-i, len(masks),
          sum(len(m) == 1 for m in masks.values()))
    return [[x, y, m] for (x, y), m in sorted(masks.items())]


if __name__ == '__main__':
    records = json.loads(Path(sys.argv[1]).read_text())
    output = {w: {p: analyse(w, p, records[w][p]) for p in ('0', '1')} for w in WORDS}
    if len(sys.argv) == 3:
        with open(sys.argv[2], 'x') as f:
            json.dump(output, f, separators=(',', ':'))
            f.write('\n')
