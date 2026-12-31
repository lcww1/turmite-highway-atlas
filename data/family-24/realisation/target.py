"""Construct a blank-start word for a prescribed 29-right traversal.

The table is a cache of certified finite histories. --search explores a
bounded prefix tree even if a cached history exists. No negative proof is
inferred from exhaustion of a finite horizon.
"""
import argparse
from collections import Counter
import csv
from pathlib import Path

BASE = Path(__file__).resolve().parent
D = ((0,1),(1,0),(0,-1),(-1,0))
LOW = (3,2,-1,-2,-2,-3,-3,-4,-4,-4,-4,-5,-5)


def zone(x,y):
    return -6<=y-x<=6 and x>=LOW[y-x+6]


def flip(n,d):
    return tuple(i-j for i,j in zip((n-5,n-4,n-2),d))


def key(n,d):
    if n<5 or len(d)!=3 or min(*d,*flip(n,d))<0:
        raise ValueError("The counts must lie in 0..n−5, 0..n−4 and 0..n−2.")
    return min(d,flip(n,d))


def prefix(n):
    return (("L"*(n-2)+"RL")*6)[:6*n-3]


def history(n,d):
    """Lift.prior in a frame with the incoming heading east at (0,0)."""
    key(n,d)
    x=y=0
    h=1
    m=n-2
    counts=Counter()
    def step(right,weight=1):
        nonlocal x,y,h
        counts[x,y]+=weight
        h=(h+(1 if right else -1))%4
        x+=D[h][0]
        y+=D[h][1]
    for a,b,c in (d,flip(n,d)):
        for gap in [0,0,1,2,8,4,4*(m-1),4*(m-1),2,4*(a+2),4*a+2,2,8,4*(b+1),
                    4*b,4*(m-1),1,8,2,1,4*m,4*c,4*c,1,4*(m-1)+2,4*(m-1),0,1,4*m]:
            step(True)
            q,r=divmod(gap,4)
            if q:
                for _ in range(4):
                    step(False,q)
            for _ in range(r):
                step(False)
    assert (x,y,h)==(2,2,1) and sum(counts.values())==80*n-68
    target=Counter()
    for (x,y),v in counts.items():
        while zone(x-2,y-2):
            x-=2
            y-=2
            target[x,y]+=v
    return target


def cycle(w,k):
    return (w*((k+len(w)-1)//len(w)))[:k]


def repeated(s):
    return (s+s).find(s,1)<len(s)


def threshold(s):
    return len(s)+int(repeated(s))


def extend(s,length):
    """Keep all of s. At most one of the two final letters gives a power."""
    if not s or length<threshold(s):
        raise ValueError("Choose a length at or above the primitive threshold.")
    w=s+"L"*(length-len(s))
    if repeated(w):
        assert length>len(s)
        w=w[:-1]+"R"
    assert not repeated(w)
    return w


def load():
    with (BASE/"prefixes.csv").open() as f:
        return list(csv.DictReader(f))


DIRECT={5:(43,),6:(53,54,55),7:(64,),8:(72,73),9:(82,)}


def direct_lengths(n,d):
    if n in (10,11,12,13,14,15,16,17):
        folder="central-732" if n==10 else ("period-812" if n==11 else "period-892" if n==12 else "period-972" if n==13 else "period-1052" if n==14 else "period-1132" if n==15 else "period-1212" if n==16 else "period-1292")
        a,b,c=key(n,d)
        with (BASE.parent/f"{folder}/lengths.csv").open() as f:
            r=next(q for q in csv.DictReader(f) if int(q["order"])==(a*(n-3)+b)*(n-1)+c)
        return tuple(map(int,r["isolated"].split()))+tuple(range(int(r["earliest_contiguous"]),int(r["width"])+1))
    if n!=8:
        return DIRECT.get(n,())
    a,b,c=key(n,d)
    order=(a*5+b)*7+c
    with (BASE.parent/"period-572/fixed8.csv").open() as f:
        return (72,73) if len(next(r["rule"] for r in csv.DictReader(f) if int(r["order"])==order))==73 else (72,)


def lookup(n,d,length=None):
    target=key(n,d)
    if n in (10,11,12,13,14,15,16,17):
        folder="central-732" if n==10 else ("period-812" if n==11 else "period-892" if n==12 else "period-972" if n==13 else "period-1052" if n==14 else "period-1132" if n==15 else "period-1212" if n==16 else "period-1292")
        index=(target[0]*(n-3)+target[1])*(n-1)+target[2]
        with (BASE.parent/f"{folder}/bounds.csv").open() as f:
            r=next(q for q in csv.DictReader(f) if int(q["order"])==index)
        B=int(r["B"])
        s=cycle(r["rule"],B)
        if length==len(r["rule"]):s=r["rule"]
        elif length is not None and 0<length<B and not repeated(s[:length]) and cycle(s[:length],B)==s:
            s=s[:length]
        # The lengths table describes the original histories. Alternate
        # entrances need their own clocks when the word wraps before entry.
        if n==11 and length is not None and length<threshold(s):
            common=BASE.parent/folder/"common"
            if length < 182:
                with (common/"shorter.csv").open() as f:
                    alt=next((q for q in csv.DictReader(f)
                              if int(q["order"])==index and int(q["length"])==length),None)
                if alt:
                    phase=tuple(int(alt[z]) for z in "abc")
                    w=alt["rule"]
                    if len(w)!=length or repeated(w) or key(11,phase)!=target:
                        raise ValueError("Invalid shorter witness")
                    return w,int(alt["time"]),phase
            with (BASE.parent/f"{folder}/common/replacements.csv").open() as f:
                alt=next((q for q in csv.DictReader(f)
                          if int(q["order"])==index and int(q["length"])==length),None)
            if alt:
                w=s[:int(alt["keep"])]+alt["suffix"]
                if len(w)!=length or repeated(w):
                    raise ValueError("Invalid alternate witness")
                return w,int(alt["time"]),tuple(int(r[z]) for z in "abc")
        return s,int(r["time"]),tuple(int(r[z]) for z in "abc")
    if n in DIRECT:
        folder=BASE.parent/("period-572" if n==8 or (n==6 and length==53) else "period-492")
        index=(target[0]*(n-3)+target[1])*(n-1)+target[2]
        direct=length in DIRECT[n] and length!=55
        if n==9 or (n==8 and length==72):
            folder=BASE.parent/"period-652"
        if direct or n in (7,8,9):
            file=folder/(f"fixed{n}.csv" if direct else "bounds.csv")
            with file.open() as f:
                r=next(r for r in csv.DictReader(f) if int(r["order"])==index)
            if n==8 and direct and length!=len(r["rule"]):
                return lookup(n,d)
            s=r["rule"] if direct else cycle(r["rule"],int(r["B"]))
            return s,int(r["time"]),tuple(int(r[z]) for z in "abc")
    if n==6:
        folder=BASE.parent/"period-412"
        src=folder/("fixed.csv" if length==55 else "bounds.csv")
        if src.exists():
            with src.open() as f:
                r=next(r for r in csv.DictReader(f) if int(r["order"])==5*target[1]+target[2])
            s=r["rule"] if length==55 else cycle(r["rule"],int(r["B"]))
            return s,int(r["time"]),tuple(int(r[z]) for z in "abc")
    matches=[r for r in load() if int(r["n"])==n and
             key(n,tuple(int(r[z]) for z in "abc"))==target]
    if not matches:
        return None
    r=min(matches,key=lambda u:int(u["B"]))
    return cycle(r["rule"],int(r["B"])),int(r["time"]),tuple(int(r[z]) for z in "abc")


def matches(g,x,y,h,target):
    dx,dy=D[h]
    lx,ly=D[(h-1)%4]
    for (a,b),v in target.items():
        if g.get((x+a*dx+b*lx,y+a*dy+b*ly),0)!=v:
            return False
    for (X,Y),v in g.items():
        a=(X-x)*dx+(Y-y)*dy
        b=(X-x)*lx+(Y-y)*ly
        if zone(a,b) and target.get((a,b),0)!=v:
            return False
    return True


def search(n,d,horizon):
    """Exact depth-first search, branching only on first use of a new index.

    Every move increments one unwrapped count. The set of queried indices is
    therefore contiguous. Both children below use the same history up to the
    branching move. The time cap makes the tree finite.
    """
    wanted={a:history(n,a) for a in (d,flip(n,d))}
    # A target's head count has to agree even before the other cells are tested.
    stack=[(prefix(n),0,0,0,0,{})]
    while stack:
        s,i,x,y,h,g=stack.pop()
        while i<=horizon:
            j=g.get((x,y),0)
            for a,t in wanted.items():
                if j==t.get((0,0),0) and matches(g,x,y,h,t):
                    return s,i,a
            if i==horizon:
                break
            if j==len(s):
                stack.append((s+"R",i,x,y,h,g.copy()))
                s+="L"
            g[x,y]=j+1
            h=(h+(1 if s[j]=="R" else -1))%4
            x+=D[h][0]
            y+=D[h][1]
            i+=1
    return None


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n",type=int)
    parser.add_argument("counts",type=int,nargs=3)
    parser.add_argument("--length",type=int,help="desired primitive length, at least B for a primitive prefix, otherwise B+1. Direct lengths are 43 at five, 53 to 55 at six, 64 at seven and 72 or 73 at eight")
    parser.add_argument("--output",type=Path,help="write the complete L/R word to a new file")
    parser.add_argument("--search",type=int,metavar="STEPS",help="explore both choices at every free read through STEPS")
    a=parser.parse_args()
    d=tuple(a.counts)
    key(a.n,d)
    result=lookup(a.n,d,a.length) if a.search is None else search(a.n,d,a.search)
    if result is None:
        message="No cached witness" if a.search is None else f"No witness through {a.search} steps"
        print(message+". Later entrances remain open.")
    else:
        s,t,first=result
        if a.length is not None and a.length<threshold(s):
            parser.error(f"The selected construction needs at least {threshold(s)} letters."
                         + (" Direct lengths include "+", ".join(map(str,direct_lengths(a.n,d)))+"." if (a.n in DIRECT or a.n in (10,11,12,13,14,15,16,17)) and a.search is None else ""))
        w=extend(s,threshold(s) if a.length is None else a.length)
        description="Direct witness." if a.length in direct_lengths(a.n,d) and a.search is None else f"Retained prefix {len(s)}."
        if a.n==11 and a.length is not None and a.search is None and t!=lookup(11,d)[1]:
            description="Alternate entrance."
        print(f"Length {len(w)}. {description} First split {first} at {t} moves. Least period {80*a.n-68}.")
        if a.output:
            with a.output.open("x") as out:
                out.write(w+"\n")
        else:
            print(w)
