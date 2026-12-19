"""Witness a swapped pair of closed walks and check the entire tape."""
from collections import Counter
from ledger1132 import table,write
from pathlib import Path
import sys

def history(w):
    x=y=h=0
    g=Counter()
    for j in range(276743):
        v=g[x,y]
        s=w[v%len(w)]
        yield (j,x,y,h,v,s),g
        g[x,y]+=1
        h=(h+(1 if s=='R'else 3))%4
        x+=(0,1,0,-1)[h]
        y+=(1,0,-1,0)[h]

def check(w,v):
    assert [i for i,(a,b) in enumerate(zip(w,v,strict=True)) if a!=b]==[324,326]
    z=[]
    for (p,g),(q,f) in zip(history(w),history(v),strict=True):
        k=p[0]
        if k<276085:
            assert p==q
            continue
        if k==276085:assert g==f and p[1:5]==q[1:5]==(3,-8,3,324)
        if k==276742:
            assert g==f and p==q and p[1:4]==(3,-9,2)
        else:assert p!=q
        z.append(dict(clock=k,x1=p[1],y1=p[2],h1=p[3],rank1=p[4],turn1=p[5],
                     x3=q[1],y3=q[2],h3=q[3],rank3=q[4],turn3=q[5]))
    a,b=[[(r['x'+i],r['y'+i]) for r in z]for i in ('1','3')]
    assert [i for i,p in enumerate(a)if p==(3,-8)]==[0,8,656]
    assert [i for i,p in enumerate(b)if p==(3,-8)]==[0,648,656]
    assert a[:9]==b[648:657] and a[8:657]==b[:649]
    return z

def replay(d):
    rules={q['source'][5:]:q['rule']for q in table(d/'extra.csv')}
    witness=check(rules['C1'],rules['C3'])
    assert check(rules['C2'],rules['C4'])==witness
    return witness
if __name__=='__main__':
    write(Path(sys.argv[2]),replay(Path(sys.argv[1])))
