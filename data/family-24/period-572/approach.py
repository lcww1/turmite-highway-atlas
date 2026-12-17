"""Build and test the three-square entrance for the 29-right family.

All counts are unwrapped and taken before the departure. In the local
frame the highway begins facing east. The earlier position faces north.
"""
import argparse,csv,sys
from collections import Counter
from pathlib import Path

BASE=Path(__file__).resolve().parent
sys.path.insert(0,str(BASE.parent/"realisation"))
import target

def table(path):
    with path.open() as f:
        return list(csv.DictReader(f))

def history(n,d,stage="reduced"):
    target.key(n,d)
    assert stage in ("full","reduced")
    if stage=="reduced" and d[2]==n-2:
        raise ValueError("Use the partner split or the longer approach for this phase.")
    v=dict(zip("abc",d))
    counts=Counter()
    for row in table(BASE/"field.csv"):
        if row["stage"]!=stage:continue
        p=int(row["x"]),int(row["y"])
        value=int(row["factor"])*n-int(row["subtract"])-v.get(row["variable"],0)
        assert p not in counts and value>=0 and target.zone(*p)
        if value:counts[p]=value
    return counts

def prefer(n,d):
    target.key(n,d)
    return target.flip(n,d) if d[2]>n-2-d[2] else d

def last(n,d):
    target.key(n,d)
    m=n-2
    reverse="L"*(4*m)+"RLRR"+"L"*(4*(m-1))+"R"+"L"*(4*m-2)+"RLR"
    if d[2]==m:
        reverse+="RR"+"L"*(4*m)+"RLRLLR"+"L"*8+"RLR"
        assert len(reverse)==16*n-11
        return (-3,-4),reverse[::-1]
    reverse+="L"
    assert len(reverse)==12*n-21
    return (2,-3),reverse[::-1]

def earlier(n,d):
    (x,y),s=last(n,d)
    g=history(n,d,"full")
    cells=Counter()
    moves=[]
    h=0
    for turn in s:
        assert target.zone(x,y)
        moves.append((x,y,turn))
        cells[x,y]+=1
        h=(h+(1 if turn=="R" else -1))%4
        x+=target.D[h][0]
        y+=target.D[h][1]
    assert (x,y,h)==(0,0,1)
    g.subtract(cells)
    assert min(g.values())>=0
    if d[2]<n-2:assert g==history(n,d)
    v=g.copy()
    prefix=target.prefix(n)
    for x,y,turn in moves:
        assert prefix[v[x,y]]==turn
        v[x,y]+=1
    assert v==target.history(n,d)
    return +g

def advance(w,g,x,y,h,t):
    for _ in range(t):
        j=g[x,y]
        h=(h+(1 if w[j%len(w)]=="R" else -1))%4
        g[x,y]+=1
        x+=target.D[h][0]
        y+=target.D[h][1]
    return x,y,h

def check_case(r):
    w=r["rule"]
    n=int(r["n"])
    T=int(r["time"])
    X,Y,H=[int(r[k]) for k in ("x","y","heading")]
    d=tuple(int(r[z]) for z in "abc")
    assert target.cycle(w,6*n-3)==target.prefix(n)
    results=[]
    g=Counter()
    x=y=h=t=0
    for phase in range(2):
        (a,b),s=last(n,d)
        U=T-len(s)
        assert U>t
        x,y,h=advance(w,g,x,y,h,U-t)
        dx,dy=target.D[H]
        assert (x,y,h)==(X+a*dx-b*dy,Y+a*dy+b*dx,(H-1)%4)
        assert target.matches(g,X,Y,H,earlier(n,d))
        results.append(dict(rule=w,phase=phase,n=n,a=d[0],b=d[1],c=d[2],
                             clock=U,x=x,y=y,heading=h,steps=len(s),entrance=T,
                             entrance_x=X,entrance_y=Y,entrance_heading=H))
        for letter in s:
            assert w[g[x,y]%len(w)]==letter
            x,y,h=advance(w,g,x,y,h,1)
        assert (x,y,h)==(X,Y,H)
        assert target.matches(g,X,Y,H,history(n,d,"full"))
        t=T
        T+=28*(n-2)+66+8*sum(d)
        X+=dx-dy
        Y+=dy+dx
        d=target.flip(n,d)
    return results

if __name__=="__main__":
    if not __debug__:raise SystemExit("Use Python with assertions enabled")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("n",type=int)
    p.add_argument("split",nargs=3,type=int)
    p.add_argument("--exact-phase",action="store_true",help="retain the specified phase even when a different one has smaller c")
    args=p.parse_args()
    n=args.n
    d=tuple(args.split)
    if not args.exact_phase:d=prefer(n,d)
    pose,s=last(n,d)
    print(f"Phase {d}. Start at {pose} facing north. After {len(s)} moves, enter at (0, 0) facing east.")
    print(s)
    print("All remaining sites on the protected rays require zero earlier departures.")
    print("x,y,departures")
    for (x,y),v in sorted(earlier(n,d).items()):
        print(f"{x},{y},{v}")
