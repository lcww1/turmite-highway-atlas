"""Extract literal cyclic orders and their independently scored minima."""
from pathlib import Path
import sys
from prepare import read,write
assert __debug__
work,out=map(Path,sys.argv[1:])
prior=set(read(out/'sample/maximum.csv')[0]['routes'].split())
champions=read(out/'expanded/maximum.csv')[0]['routes'].split()
by={r['representative']:r for r in read(out/'expanded/routes.csv')}
scores={};raw={}
for key in ('fifteen','sixteen','wider'):
    for row in read(out/key/'route.csv'):scores[row['word']]=row
    with (work/(key+'.bin')).open('rb')as f:
        for line in (work/(key+'.in')).read_text().splitlines():
            w,p,*_=line.split()
            if w in champions:
                raw[w]=''.join(w[i]for i in f.read(int(p)))
            else:f.seek(int(p),1)
records=[]
for w in champions:
    r=scores[w]
    f=by[w]
    records.append(dict(source=w,period=f['period'],required=f['K'],original=int(bool(prior&set(f['blank_rules'].split()))),
                        phase=r['turn_phase'],minimum=r['turn_min'],ties=r['turn_ties'],maximum=r['turn_max'],
                        dx=r['norm_dx'],dy=r['norm_dy'],turns=raw[w]))
write(out/'family.csv',records)
write(out/'short-list.csv',[{k:v for k,v in r.items()if k!='turns'}for r in records])
