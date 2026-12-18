"""External counts immediately before the last return to H."""
from pathlib import Path
import sys,csv
BASE=Path(__file__).resolve().parent
sys.path[:0]=[str(BASE.parent/p)for p in ('period-652','period-572','realisation')]
from boundary import *
def profile(r):
    n=int(r['n'])
    d=tuple(int(r[k])for k in 'abc')
    x,y,h=(int(r[k]) for k in ('x','y','heading'))
    t=int(r['time'])
    w=r['rule']
    dx,dy=D[h]
    if d[2]==n-2:
        x+=dx-dy;y+=dy+dx
        t+=28*(n-2)+66+8*sum(d)
        d=target.flip(n,d)
    p=(-dx*x-dy*y,dy*x-dx*y,(1-h)%4)
    init=p[:2]
    g=Counter()
    pos=((-1,-5),(0,-4))
    U=((0,-5),(1,-4))
    J=((1,-5),(2,-4))
    v=Counter()
    for i in range(t-12*n+21):
        q=p[:2]
        letter=w[g[q]%len(w)]
        if q in U:v[q,'S' if p[2]==2 else 'N',letter]+=1
        if q in pos and p[2]==3:v[q]+=1
        g[q]+=1
        p=turn(p,letter)
    assert p==P['H']
    assert Counter({q:k for q,k in g.items()if target.zone(*q)})==approach.history(n,d)
    row=dict(n=n,order=r['order'],rule=w)
    for z,a,b,c in zip("FG",pos,U,J):
        row[z]=v[a]
        row[z+'pre']=g[b]
        row[z+'east']=g[c]
        row[z+'south']=v[b,'S','R']+v[b,'S','L']
        row[z+'sr']=v[b,'S','R']
        row[z+'nr']=v[b,'N','R']
        assert v[a]==v[b,'S','R']+v[b,'N','L']+int(init==a)
    return row
def dataset(root):
    return [r for f in ('492/fixed5','572/fixed6','492/fixed7','572/roster8','652/roster8','652/roster9') for r in approach.table(root/('period-'+f+'.csv'))]
if __name__=='__main__':
 rows=dataset(Path(__import__('boundary').__file__).parent.parent)+[r for f in sys.argv[1:] for r in approach.table(Path(f))]
 data=[profile(r) for r in rows]
 for z in 'FG':
    print(z,Counter((q[z]-q['n']+1,q[z+'pre']-2*q['n']+3,q[z+'east']-q['n']+2,q[z+'south']-q['n']+1,q[z+'sr'],q[z+'nr']) for q in data).most_common(10))
 with open('collar.csv','w')as f:
    w=csv.DictWriter(f,list(data[0]),lineterminator='\n');w.writeheader();w.writerows(data)
