"""All seven-letter endings of a fixed 301-letter prefix."""
from pathlib import Path
from collections import Counter
from ledger1292 import table,write
from itertools import product,combinations,groupby
import os,sys,subprocess
import twins,classes
def parity(w):
    return ''.join(str(w[:i+1].count('L')%2)for i in range(len(w)))
def cube(data):
    prefix=os.path.commonprefix([q['rule'] for q in data])
    assert len(prefix)==301 and len(data)==128
    words={r['rule']:r for r in data}
    rows=[]
    for i,t in enumerate(product('LR',repeat=7)):
        w=''.join(t)
        q=words[prefix+w]
        s=parity(w)
        rows.append(dict(id=i,ending=w,bits=s[:6],weight=s[:6].count('1'),last=int(s[-1]),time=int(q['time']),module='Meet'+q['source'][5:],rule=q['rule'],group=int(q['time']),phase=1309,x=8,y=-20,heading=2))
        assert tuple(int(q[k])for k in ('a','b','c','order','length','period','x','y','heading'))==(6,9,4,1030,308,1212,8,-20,2)
    return sorted(rows,key=lambda r:(r['time'],r['id']))
def check(data,ps,ws):
    assert len(ps)==857 and all(int(p["same"]) for p in ps)
    assert len(set(q['time']for q in data))==19
    pairs={(int(r['left']),int(r['right'])):r for r in ps}
    loops={(int(r['left']),int(r['right'])):r for r in ws}
    for k in (2,3):
        for last in (0,1):
            g=[q for q in data if int(q['weight'])==k and int(q['last'])==last]
            assert len(g)==(15 if k==2 else 20)
            assert len({q['time']for q in g})==1
            edges=0;count=0;fail=0;equal=0
            for a,b in combinations(g,2):
                i,j=int(a['id']),int(b['id'])
                r=pairs[i,j]
                u,v=a['bits'],b['bits']
                count+=1
                equal+=int(r['same'])
                ix=[m for m in range(6)if u[m]!=v[m]]
                move=len(ix)==2 and ix[0]+1==ix[1]
                edge=int(r['failed'])==-1 and int(r['swaps'])==1
                edges+=edge
                fail+=edge!=move
            assert equal==count and fail==0 and edges==(30 if k==3 else 20)
            print(k,last,g[0]['time'],count,equal,edges,fail,flush=True)
if __name__=='__main__':
    d=Path('work/site')
    rows=cube(table(d/'group.csv')+table(d/'extra.csv'))
    ps,ws=twins.compare(rows,'work/twins')
    for name,values in [('cube',rows),('cube-pairs',ps),('cube-walks',ws)]:write(d/(name+'.csv'),values)
    check(rows,ps,ws)
