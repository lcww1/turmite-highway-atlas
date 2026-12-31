"""Track actual trips by reading the blank physical walk, independently of seams.py."""
import csv
import sys


def heights(a, b):
    return max(abs(a), abs(b)), a, b, -a, -b


def run(steps):
    names = ['radius', 'east', 'north', 'west', 'south']
    peaks = [0] * 5
    opened = [0] * 5
    gap = [None] * 5
    simple = [0] * 5
    exceptional = [0] * 5
    changed = [0] * 5
    deepest = [0] * 5
    x = y = heading = 0
    grid = {}
    rows = []
    directions = [(0, 1), (1, 0), (0, -1), (-1, 0)]
    rights = previous = 0
    face = (0, 0)
    old = heights(*face)
    for t in range(1, steps + 1):
        site = x, y
        colour = grid.get(site, 0)
        grid[site] = (colour + 1) % 5
        turn = 'LLRRL'[colour]
        heading = (heading + (1 if turn == 'R' else -1)) % 4
        dx, dy = directions[heading]
        x, y = x + dx, y + dy
        if turn == 'L':
            continue
        rights += 1
        here = (x + int(heading in (2, 3)), y + int(heading in (1, 2)))
        current = heights(*here)
        for k, level in enumerate(current):
            m = peaks[k]
            if level > m:
                if k == 0:
                    if level >= 3 and rights < 19 * level:
                        raise ValueError(('right turns by record', level, rights))
                    if m >= 12 and rights - previous < 19:
                        raise ValueError(('right turns since record', level, rights - previous))
                    if level in (3, 12) and rights != {3: 93, 12: 72104}[level]:
                        raise ValueError(('record check', level, rights))
                    previous = rights
                if m >= 3:
                    required = 4 if k != 0 and m >= 4 else 3
                    if gap[k] is not None or exceptional[k] < 2 or deepest[k] < required:
                        raise ValueError((t, names[k], m))
                    rows.append((names[k], m, opened[k], t, deepest[k], simple[k],
                                 exceptional[k], changed[k]))
                peaks[k], opened[k] = level, t
                deepest[k] = simple[k] = exceptional[k] = changed[k] = 0
            elif m >= 3:
                deepest[k] = max(deepest[k], m - level)
                if old[k] == m - 2 and level == m - 3:
                    gap[k] = face, site, colour
                elif old[k] == m - 3 and level == m - 2:
                    origin, edge, start = gap[k]
                    if edge == site and (start, colour) == (2, 3):
                        simple[k] += 1
                    else:
                        exceptional[k] += 1
                        changed[k] += int(origin != here)
                    gap[k] = None
        face, old = here, current
    if steps >= 1_000_000 and peaks[0] < 13:
        raise ValueError('missing initial record intervals')
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow('height,m,first,next,depth,retraced,exceptional,changed_face'.split(','))
    out.writerows(rows)


if __name__ == '__main__':
    run(1_000_000)
