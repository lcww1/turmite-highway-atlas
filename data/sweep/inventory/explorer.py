"""Build the dependency-free route explorer from the verified records."""
from family import rows, PREFIX
from joinrows import refine
from functools import lru_cache
from pathlib import Path
from collections import defaultdict
import json,sys

def render(out):
    starts=defaultdict(list)
    for rec in rows(out/'family-seeds.csv'):
        starts[rec['source']].append([int(rec[k])for k in ('x','y','colour')])
    records=[]
    for r in rows(out/'family.csv'):
        s=r['turns'];phase=int(r['phase'])
        rec=dict(source=r['source'],cycle=s[phase:]+s[:phase],k=int(r['required']),
                 delta=[int(r['dx']),int(r['dy'])],seed=starts[r['source']])
        assert len(rec['seed'])==int(r['minimum'])
        records.append(rec)
    g=refine(rows(out/'family.csv'))
    nodes={n:i for i,n in enumerate(g)}
    nodes[-2]=-1
    assert nodes[-1]==0
    @lru_cache(None)
    def count(i):
        return 1 if i==-2 else sum(count(j)for j,d,r in g[i])
    assert count(-1)==79546
    edges=[[[nodes[j],d,row,count(j)]for j,d,row in g[i]]for i in g]
    template=Path(__file__).with_name('explorer.template.html').read_text()
    template=template.replace('__GRAPH__',json.dumps(edges,separators=(',',':'))).replace('__REACH__',Path(__file__).with_name('reach.js').read_text())
    (out/'explorer.html').write_text(template.replace('__RECORDS__',json.dumps(records,separators=(',',':'))))
if __name__=='__main__':render(Path(sys.argv[1]))

