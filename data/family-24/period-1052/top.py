"""Select the shortest unwrapped successes within each completed census."""
import csv,sys
from pathlib import Path
from five import source
from proof1052 import label
def best(d,p):
    rows=list(csv.DictReader((d/f'more{p}.csv').open()))
    return min(rows,key=lambda r:(len(r['rule']),int(r['time'])))
def top(d,p):
    r=best(d,p)
    return source(d,r).replace('Plus'+str(p),label(r)).replace('Five'+str(p),'Top'+str(p))
if __name__=='__main__':
    p=int(sys.argv[2])
    Path('Top'+str(p)+'.lean').write_text(top(Path(sys.argv[1]),p))
