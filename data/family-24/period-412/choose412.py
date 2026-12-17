"""Select the fastest aligned entrances at 55 and shortest proved retained prefixes."""
from pathlib import Path
import csv
def read(p):
    with p.open() as f:
        return list(csv.DictReader(f))
def choose(base):
    current=read(base/"witnesses.csv")
    old=[r for r in read(base.parent/"realisation"/"prefixes.csv") if r['n']=='6']
    for r in old:
        j=sum(int(r[v])*b for v,b in zip('abc',(15,5,1)))
        r['order']=str(min(j,29-j))
    entrants=[]
    bounds=[]
    for i in range(15):
        direct=[r for r in current if int(r["length"])==55 and int(r["order"])==i]
        entrants.append(min(direct,key=lambda r:(int(r['time']),r['rule'])))
        anyword=[r for r in old+current if int(r['order'])==i and r['threshold']==r['B']]
        best=min(anyword,key=lambda r:(int(r['B']),int(r['time']),r['rule']))
        bounds.append({k:best[k] for k in old[0]})
    return entrants,bounds
