"""Generate one order-226 query per source and three positive controls."""
import csv
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / 'realisation'))
import target


def emit(row, keep):
    x, y, heading = map(int, (row['x'], row['y'], row['heading']))
    split = tuple(int(row[k]) for k in 'abc')
    assert heading == 1
    prior = target.history(11, split)
    print(row['rule'][:keep], x, y, int(row['order']), len(prior),
          *(z for (a, b), count in prior.items() for z in (a, b, count)))


if __name__ == '__main__':
    with (HERE / 'shorter.csv').open() as f:
        rows = {(int(r['length']), int(r['order'])): r for r in csv.DictReader(f)}
    for order in [96, 136, 206]:
        emit(rows[165, order], 165)
    for length in [166, 167, 168]:
        emit(rows[length, 226], 145)
