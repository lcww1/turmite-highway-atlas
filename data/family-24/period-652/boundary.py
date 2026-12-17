"""Compile the boundary schedule. Strings give counts of left turns
in units of four after consecutive right turns, with a possible tail."""
import csv,sys
from pathlib import Path
BASE=Path(__file__).resolve().parent
sys.path[:0]=[str(BASE.parent/"realisation"),str(BASE.parent/"period-572")]
import target,approach
from collections import Counter
P=dict(zip("ABCDEFGH",[(-5,0,0),(-4,-3,0),(-4,-2,1),(-3,-4,0),(-2,-5,0),(-1,-5,3),(0,-4,3),(2,-3,0)]))
# A string is a number of single or double left returns. A list gives
# the gaps after successive right turns. Each tuple is (laps,extra).
ops=[
 ("E","m"),("B","m"),("E",["m",0]),("F","d.c"),("E","1"),("D","m"),
 ("B",["m",0,0]),("B","1"),("D","2"),("E",[1,"m",0]),("G","m-d.c"),
 ("F","m-d.c"),("F",[1,("m-1",2),0]),("D","m-1"),("B",[1,"m",0,0,1,1]),
 ("A","m-1"),("C","m-1"),("B","d.a+2"),("D","2"),("E","d.b+1"),
 ("D",["2",2,1,"m",0]),("H","d.c"),("G","d.c"),
 ("G",[1,("m-1",2),"m-1",0,1,"m",0,0,1,2,0]),("C","2"),("A","1"),
 ("A",["m-1","m-1",0]),("C",["m-1-d.a",0]),("B","m-3-d.a"),
 ("D",["2","m-1-d.b",0]),("E","m-2-d.b"),("D","m-1"),
 ("D",[1,"2",2,1,"m","m-d.c",1]),("H","m-1-d.c")]
def turn(p,r):
 x,y,h=p
 h=(h+(1 if r=='R' else -1))%4
 return x+target.D[h][0],y+target.D[h][1],h
def steps(op):
 for gap in op:
    yield 'R'
    if isinstance(gap,str):yield gap
    elif isinstance(gap,tuple):
        yield gap[0]
        yield from 'L'*gap[1]
    else:yield from 'L'*gap
def value(v,m,d):
 a,b,c=d
 return {'1':1,'2':2,'m':m,'m-1':m-1,'m-d.c':m-c,'d.a+2':a+2,
         'd.b+1':b+1,'d.c':c,'m-1-d.a':m-1-a,'m-3-d.a':m-3-a,
         'm-1-d.b':m-1-b,'m-2-d.b':m-2-b,'m-1-d.c':m-1-c}[v]
def trips(n,d):
 target.key(n,d)
 m=n-2
 if d[2]>=m:raise ValueError("Use the other phase.")
 for name,op in ops:
    if isinstance(op,str):
        for _ in range(value(op,m,d)):yield name,'LL' if name in 'CH' else 'L'
    else:yield name,''.join(t if t in ('L','R') else 'L'*(4*value(t,m,d)) for t in steps(op))
def build(n,d):
 import approach
 w=target.prefix(n)
 g=Counter()
 profile=Counter()
 for name,seq in trips(n,d):
    p=P[name]
    for t in seq:
        assert target.zone(*p[:2]) and w[g[p[:2]]]==t
        g[p[:2]]+=1
        p=turn(p,t)
    assert not target.zone(*p[:2])
    profile[name,p]+=1
 assert sum(profile.values())==12*n-11
 assert g==approach.history(n,d)
 return profile

D=target.D


def visits(r,phase=0):
 w=r["rule"]
 n=int(r["n"])
 d=tuple(int(r[k]) for k in 'abc')
 x,y,h=map(int,(r["x"],r["y"],r["heading"]))
 dx,dy=D[h]
 t=int(r["time"])
 if phase:
    x+=dx-dy
    y+=dy+dx
    t+=28*(n-2)+66+8*sum(d)
    d=target.flip(n,d)
 u=t-len(approach.last(n,d)[1])
 x,y,H=-dx*x-dy*y,dy*x-dx*y,(1-h)%4
 g=Counter()
 tracks=[]
 for k in range(u):
    z=target.zone(x,y)
    j=g[x,y]
    letter=w[j%len(w)]
    if z:
        if not tracks or tracks[-1][-1][0]+1!=k:tracks.append([])
        tracks[-1].append((k,x,y,H,j,letter))
    g[x,y]+=1
    H=(H+(1 if letter=='R' else -1))%4
    x+=D[H][0];y+=D[H][1]
 assert ((x,y),H)==(approach.last(n,d)[0],0)
 return tracks,d

LABEL={v:k for k,v in P.items()}

def simulate(n,entries):
    w=target.prefix(n)
    g=Counter()
    paths=[]
    for name in entries:
        p=P[name]
        s=''
        while target.zone(*p[:2]):
            z=p[:2]
            k=g[z]
            if k>=len(w):raise ValueError("Needs another letter")
            g[z]+=1
            s+=w[k]
            p=turn(p,s[-1])
        paths.append((name,s,p))
    return g,paths

def observe(r):
    """Use the first certified phase, except when only its partner is short."""
    n=int(r["n"])
    phase=int(int(r["c"])==n-2)
    vv,d=visits(r,phase)
    direct=list(trips(n,d))
    order="".join(a for a,t in direct)
    calls="".join(LABEL[t[0][1:4]] for t in vv)
    want=build(n,d)
    g,results=simulate(n,calls)
    assert g==approach.history(n,d)
    times=[leg[0][0] for leg in vv]
    for (name,s,exit),leg in zip(results,vv,strict=True):
        assert s==''.join(p[-1] for p in leg)
        assert exit==turn(leg[-1][1:4],leg[-1][-1])
    pairs=Counter((name,q) for name,s,q in results)
    inlets=Counter(x for x,y in pairs.elements())
    exits=Counter(y for x,y in pairs.elements())
    return dict(n=n,order=int(r["order"]),rule=r["rule"],phase=phase,
        a=d[0],b=d[1],c=d[2],visits=len(calls),departures=sum(g.values()),
        same_inlets=int(inlets==Counter(x for x,y in want.elements())),
        same_exits=int(exits==Counter(y for x,y in want.elements())),
        same_pairs=int(pairs==want),same_order=int(calls==order),
        proposed=order,observed=calls,clocks=' '.join(map(str,times)))

def main():
    import argparse
    parser=argparse.ArgumentParser(description="Prepare the protected region using the eight inlets")
    parser.add_argument("n",type=int)
    parser.add_argument("split",nargs=3,type=int)
    parser.add_argument("--observed",action="store_true",help="Show a selected blank run with the same cyclic order")
    opts=parser.parse_args()
    n=opts.n
    d=tuple(opts.split)
    target.key(n,d)
    if opts.observed:
        a,b,c=target.key(n,d)
        j=(a*(n-3)+b)*(n-1)+c
        with open(BASE/'visits.csv') as f:
            r=next((r for r in csv.DictReader(f) if int(r['n'])==n and int(r['order'])==j),None)
        if not r:raise SystemExit("No recorded example in this study")
        d=tuple(int(r[z]) for z in 'abc')
        calls=r['observed']
        times=list(map(int,r['clocks'].split()))
        print("Observed",r['rule'])
    else:
        if d[2]==n-2:d=target.flip(n,d)
        calls=''.join(z for z,_ in trips(n,d))
        times=['']*len(calls)
        print("Prescribed interior trips. The exterior is unspecified.")
    print("Split",d)
    print("trip,inlet,clock,departures,exit_x,exit_y,heading")
    field,rr=simulate(n,calls)
    for j,(t,(name,s,(x,y,h))) in enumerate(zip(times,rr,strict=True),1):
        print(j,name,t,len(s),x,y,"NESW"[h],sep=',')
    assert field==approach.history(n,d)
    print(len(rr),"trips and",sum(field.values()),"protected departures")

if __name__=='__main__':main()
