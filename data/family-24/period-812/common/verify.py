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
    extra = {}
    alternate = []
    for r in rows(HERE / 'shorter.csv'):
        k = int(r['length']), int(r['order'])
        w = r['rule']
        need(k not in changed and len(w) == k[0] and set(w) == {'L', 'R'} and
             w.startswith(target.prefix(11)) and not target.repeated(w), k)
        need(play(w, int(r['time']), r) == int(r['peak']), k)
        if k in extra:
            need(k == (178, 206) and w != extra[k]['rule'] and
                 tuple(int(r[z]) for z in 'abc') ==
                 target.flip(11, tuple(int(extra[k][z]) for z in 'abc')), k)
            alternate.append(k)
        else:
            extra[k] = r
    need(alternate == [(178, 206)], 'second phase of order 206')
    need(min(m for m, _ in extra) == 165, 'shortest records')
    initial = [play(r['rule'], int(r['time']), r) for r in base]
    print('Replayed all 280 base entrances.')
    seen = set()
    for length in range(165, 192):
        export = io.StringIO()
        out = csv.writer(export, lineterminator="\n")
        out.writerow("order,a,b,c,rule,time,x,y,heading".split(','))
        count = 0
        words = set()
        for order, (row, rule, peak) in enumerate(zip(base, tab, initial)):
            if (length, order) == (165, 226):
                continue
            t = int(row['time'])
            s = rule['prefix']
            need(target.cycle(row['rule'], peak) == s and len(s) == peak, (order, 'base'))
            if length >= target.threshold(s):
                w = target.extend(s, length)
            else:
                w = s[:length]
            if target.repeated(w) or target.cycle(w, peak) != s:
                seen.add((length, order))
                count += 1
                if (length, order) in extra:
                    row = extra[length, order]
                    w, t = row['rule'], int(row['time'])
                else:
                    r = changed[length, order]
                    keep = int(r['keep'])
                    need(63 <= keep <= min(peak, length), 'bad cut')
                    w = s[:keep] + r['suffix']
                    t = int(r['time'])
                    play(w, t, row)
            need(len(w) == length and set(w) == {'L','R'} and
                 w.startswith(target.prefix(11)) and not target.repeated(w), (length, order))
            out.writerow([order, *[row[k] for k in 'abc'], w, t,
                          row['x'], row['y'], row['heading']])
            if length <= 182 or (length, order) in changed:
                phase = tuple(int(row[k]) for k in 'abc')
                for d in (phase, target.flip(11, phase)):
                    start, clock, actual = target.lookup(11, d, length)
                    need((target.extend(start, length), clock, actual) == (w, t, phase),
                         (length, order, 'lookup'))
            words.add(w)
        need(len(words) == (279 if length == 165 else 280), length)
        print(f'{length} letters, {count} replacements, {len(words)} primitive witnesses')
        if length in {165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 178, 182}:
            dest = HERE / ('partial165.csv' if length == 165 else f'words{length}.csv')
            if sys.argv[1:] == ['--export']:
                dest.write_text(export.getvalue())
            need(dest.read_text() == export.getvalue(), f'stale {length}-letter export')
    need(seen == set(changed) | set(extra), 'unused rows')


if __name__ == '__main__':
    verify()
