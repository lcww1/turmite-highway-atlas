"""Check the shorter common lengths without a search, starting from blank."""
import csv
import io
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "realisation"))
import target


def rows(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def need(ok, context):
    if not ok:
        raise ValueError(context)


def play(w, time, row):
    x = y = h = 0
    grid = {}
    for _ in range(time):
        j = grid.get((x, y), 0)
        grid[x, y] = j + 1
        h = (h + (1 if w[j % len(w)] == 'R' else -1)) % 4
        x += target.D[h][0]
        y += target.D[h][1]
    pose = tuple(int(row[z]) for z in ('x', 'y', 'heading'))
    split = tuple(int(row[z]) for z in 'abc')
    a, b, c = target.key(11, split)
    need(80*a + 10*b + c == int(row['order']), 'incorrect order')
    need((x, y, h) == pose, (time, 'pose', (x, y, h), pose))
    need(target.matches(grid, x, y, h, target.history(11, split)), (time, 'entrance'))
    return max(grid.values())


def verify():
    base = rows(HERE.parent / 'fixed11.csv')
    tab = rows(HERE.parent / 'lengths.csv')
    for table in (base, tab):
        need([int(r['order']) for r in table] == list(range(280)), 'incomplete order set')
    repl = rows(HERE / 'replacements.csv')
    changed = {(int(r['length']), int(r['order'])): r for r in repl}
    need(len(changed) == len(repl), 'repeated replacement')
    initial = [play(r['rule'], int(r['time']), r) for r in base]
    print('Replayed all 280 base entrances.')
    export = io.StringIO()
    out = csv.writer(export, lineterminator="\n")
    out.writerow("order,a,b,c,rule,time,x,y,heading".split(','))
    seen = set()
    for length in (178, 181, *range(182, 192)):
        total = 279 if length < 182 else 280
        count = 0
        words = set()
        for order, (row, rule, peak) in enumerate(zip(base, tab, initial)):
            if total == 279 and order == 206:
                continue
            t = int(row['time'])
            s = rule['prefix']
            need(target.cycle(row['rule'], peak) == s and len(s) == peak, (order, 'base'))
            if length >= target.threshold(s):
                w = target.extend(s, length)
            else:
                w = s[:length]
            if target.repeated(w) or target.cycle(w, peak) != s:
                r = changed[length, order]
                keep = int(r['keep'])
                need(63 <= keep <= min(peak, length), 'bad cut')
                w = s[:keep] + r['suffix']
                t = int(r['time'])
                measured = play(w, t, row)
                seen.add((length, order))
                print(length, order, t, measured)
                count += 1
            need(len(w) == length and set(w) == {'L','R'} and
                 w.startswith(target.prefix(11)) and not target.repeated(w), (length, order))
            if length == 182:
                out.writerow([order, *[row[k] for k in 'abc'], w, t,
                              row['x'], row['y'], row['heading']])
            if length == 182 or (length, order) in changed:
                phase = tuple(int(row[k]) for k in 'abc')
                for d in (phase, target.flip(11, phase)):
                    start, clock, actual = target.lookup(11, d, length)
                    need((target.extend(start, length), clock, actual) == (w, t, phase),
                         (length, order, 'lookup'))
            words.add(w)
        need(len(words) == total, length)
        print(f'{length} letters, {count} replacements, {total} primitive witnesses')
    need(seen == set(changed), 'unused rows')
    dest = HERE / 'words182.csv'
    if sys.argv[1:] == ['--export']:
        dest.write_text(export.getvalue())
    need(dest.read_text() == export.getvalue(), 'stale 182-letter export')


if __name__ == '__main__':
    verify()
