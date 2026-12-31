"""Measure arrivals at V on the alternate approaches at the short-phase cutoff."""
import sys
from collections import Counter
from verify import HERE, rows, need

sys.path.insert(0, str(HERE.parent.parent / 'period-732'))
import collar

if not __debug__:
    raise SystemExit('Enable assertions for the historical collar checker')
base = rows(HERE.parent / 'fixed11.csv')
tab = rows(HERE.parent / 'lengths.csv')
counts = Counter()
for r in rows(HERE / 'replacements.csv'):
    i = int(r['order'])
    w = tab[i]['prefix'][:int(r['keep'])] + r['suffix']
    p = collar.profile(dict(base[i], rule=w, time=int(r['time'])))
    north = p['Gpre'] - p['Gsouth']
    counts[north, p['G'], p['F'], p['Feast'], p['Geast']] += 1
extra = rows(HERE / 'shorter.csv')
for r in extra:
    p = collar.profile(dict(base[int(r['order'])], **r))
    north = p['Gpre'] - p['Gsouth']
    counts[north, p['G'], p['F'], p['Feast'], p['Geast']] += 1
print('N, G, F, J visits, K visits, spellings')
for k, v in sorted(counts.items()):
    print(*k, v)
need(counts == Counter({(9, 10, 10, 9, 9): 53 + len(extra)}), 'unexpected exterior counts')
