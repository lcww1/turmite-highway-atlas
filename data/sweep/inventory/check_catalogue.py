"""Cross-check the derived catalogue, including synthetic vs measured provenance."""
from pathlib import Path
from family import rows
from hashlib import sha256
import sys
assert __debug__
out,work=map(Path,sys.argv[1:])
events=out/'spliced'
base=rows(events/'periods.csv')
plus=rows(events/'extended.csv')
totals={int(r['period']):int(r['total'])for r in plus}
assert len(totals)==66 and not ({548,1252}&totals.keys())
assert totals[808]==totals[856]==16513
assert sum(totals.values())==79546
assert sum(k*n for k,n in totals.items())==65402336
assert sum(int(r['extra'])for r in plus)==75978
assert {r['period']:r['orders']for r in base}=={r['period']:r['splice']for r in plus if int(r['splice'])}
assert sum(int(r['original'])for r in base)==81
independent={int(k):int(n)for k,n in (s.split(',')for s in (work/'orders.log').read_text().splitlines()[3:])}
assert totals==independent
digest=sha256()
with (work/'all-orders.txt').open('rb')as f:
    for b in iter(lambda:f.read(65536),b''):digest.update(b)
assert digest.hexdigest()=='5a68e3362d5f044eda51f911c8f0ca661c3aeab6cd0690bea0e6ebe81db3d340'
print('All 79,546 orders checked. Five-stage count and decompressed SHA-256 verified.')
