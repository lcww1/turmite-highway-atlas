"""Classify both lag-812 exceptions from the order-226 suffix search."""
import csv
from pathlib import Path
import rays

HERE = Path(__file__).resolve().parent


def classify(rule, clock):
    """Match every phase at every cyclic offset, then replay the matching rays."""
    grid = {}
    z, h = 0j, 1j
    turns = []
    poses = []
    for t in range(clock):
        if t >= clock - 812:
            poses.append((z, h))
        j = grid.get(z, 0)
        c = rule[j % len(rule)]
        if t >= clock - 812:
            turns.append(c)
        grid[z] = j + 1
        h *= 1j if c == 'L' else -1j
        z += h
    shift = z - poses[0][0]
    if h != poses[0][1] or shift != -2 + 2j:
        raise ValueError((rule, shift, h))
    cyclic = ''.join(turns + turns[:-1])
    matches = []
    for i in range(560):
        phase = i // 80, i // 10 % 8, i % 10
        a, b, c = phase
        block = rays.schedule(a, b, c) + rays.schedule(6-a, 7-b, 9-c)
        offset = cyclic.find(block)
        if offset >= 0:
            if cyclic.find(block, offset + 1) >= 0:
                raise ValueError("ambiguous rotation")
            order = min(i, 559 - i)
            start = clock - 812 + offset
            rays.check(rule, start, order, phase)
            matches.append((order, phase, start, poses[offset]))
    return matches


if __name__ == '__main__':
    with (HERE / 'shorter.csv').open() as f:
        source = {int(r['length']): r['rule'][:145] for r in csv.DictReader(f)
                  if r['order'] == '226'}
    for length, suffix, clock, wanted in [
        (167, 'RLRLLRLLRRLRLRLRRRRR', 176671, 210),
        (168, 'LLLLLLRLLRLRLLLRLRLR', 194918, 110),
    ]:
        rule = source[length] + suffix
        matches = classify(rule, clock)
        if len(rule) != 165 or len(matches) != 2 or {m[0] for m in matches} != {wanted}:
            raise ValueError((rule, matches))
        print(length, suffix, clock, matches)
