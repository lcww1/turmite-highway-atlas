"""Check the home-trip counts used as lower bounds on half-height excursions."""
import csv
from pathlib import Path
import sys

with Path(sys.argv[1]).open() as f:
    rows = [r for r in csv.DictReader(f) if 21 <= int(r['shell']) <= 41]
if [int(r['shell']) for r in rows] != list(range(21, 42)):
    raise ValueError('Expected exactly one row per opening')
if any(int(r['exact5']) != 1 for r in rows):
    raise ValueError('Count marked as a lower bound')
counts = [(int(r['back5']), int(r['shell'])) for r in rows]
if min(counts)[0] < 200:
    raise ValueError('Home-trip lower bound insufficient')
print('Total', sum(c for c, _ in counts), 'minimum and opening', min(counts))
