#!/usr/bin/env python3
"""Standalone proof check for the 83 paths. Only Python 3.10+ and family.csv."""
import csv
from collections import defaultdict
from pathlib import Path
import sys

PREFIX="LLRLRRLLLLL"
X=[0,1,0,-1]
Y=[1,0,-1,0]
def verify(row):
    word=row['source'];p=int(row['period']);s=row['turns'];k=int(row['required'])
    assert len(s)==p and set(s)==set('LR')
    # Build one generator from its cyclic turns, with initial heading north.
    x=y=h=0
    pose=[];moves=[]
    for c in s:
        pose.append((x,y,h))
        h=(h+(1 if c=='R'else -1))%4
        x+=X[h];y+=Y[h]
        moves.append(h)
    dx=x;dy=y
    assert h==0 and abs(dx)==abs(dy)>0
    # No proper rotational symmetry of the heading list can carry this path.
    assert bytes(moves)not in (bytes(moves)*2)[1:-1]
    sign=1 if dx>0 else -1
    bound=max(sign*x for x,y,h in pose)
    # Clip only in the forward x direction. Every later site translates back
    # to one of the final |dx| columns, with the same complete visit history.
    departures=defaultdict(list)
    for i,(x,y,_)in enumerate(pose):
        t=i
        while sign*x<=bound:
            departures[x,y].append((t,s[i]))
            x+=dx;y+=dy;t+=p
    histories={z:''.join(c for _,c in sorted(times))for z,times in departures.items()}
    assert max(map(len,histories.values()))==k
    assert (word*k)[:k]==PREFIX[:k]
    # Direct local histories give a lower bound at every possible starting cut.
    # At first use a cell is either blank or must cost at least one.
    prices=[0]*p;forced=[]
    for (x,y),events in departures.items():
        d=(bound-sign*x)//abs(dx)
        remote=histories[x+d*dx,y+d*dy]
        history=histories[x,y]
        assert remote==PREFIX[:len(remote)] and remote.endswith(history)
        start=0
        for i,(t,_) in enumerate(sorted(events)):
            stop=min(t+1,p)
            if history[i:]!=PREFIX[:len(history)-i]:
                rank=len(remote)-len(history)+i
                assert rank>0 and PREFIX[rank:len(remote)]==history[i:]
                forced.append((start,stop,x,y,rank))
                for j in range(start,stop):prices[j]+=1
            if stop==p:break
            start=stop
    need=min(prices);phase=prices.index(need)
    assert (phase,need,prices.count(need),max(prices))==tuple(int(row[key])for key in ('phase','minimum','ties','maximum'))
    x0,y0,h0=pose[phase]
    def rotate(x,y):
        for _ in range(h0):x,y=-y,x
        return x,y
    target=rotate(dx,dy)
    assert target==(int(row['dx']),int(row['dy']))
    # A single raw rank is admissible for every compatible word of this family.
    seed={rotate(x-x0,y-y0):c for a,b,x,y,c in forced if a<=phase<b}
    assert len(seed)==need and max(seed.values())<k-2
    return s[phase:]+s[:phase],seed,target,k
def play(s,seed,word,n):
    x=y=h=0
    board=seed.copy()
    for t in range(n):
        i=board.get((x,y),0)
        assert word[i]==s[t%len(s)]
        board[x,y]=(i+1)%len(word)
        h=(h+(1 if word[i]=='R'else -1))%4
        x+=X[h];y+=Y[h]
    return (x,y,h),{k:v for k,v in board.items()if v}
def rows(path):
    with path.open() as f:return list(csv.DictReader(f))
def main(path,dest=None):
    table=rows(path)
    assert len(table)==83 and sum(r['original']=='1'for r in table)==70
    seen=[];seeds=[]
    for row in table:
        s,seed,(dx,dy),k=verify(row)
        assert all(len(t)!=len(s)or s not in t*2 for t in seen)
        seen.append(s)
        for n in range(7,12):
            word=PREFIX[:n]
            if (word*k)[:k]!=PREFIX[:k]:continue
            assert n>=k-2
            end,_=play(s,seed,word,2*len(s))
            assert end==(2*dx,2*dy,0)
        for (x,y),c in sorted(seed.items()):seeds.append([row['source'],x,y,c])
    for k in [9,10,11]:
        admitted=[r for r in table if int(r['required'])<=k]
        shortest=min(i for i in range(1,k+1)if (PREFIX[:i]*k)[:k]==PREFIX[:k])
        assert shortest==k-2
        print(PREFIX[:shortest],len(admitted),'different orders,',len({r['period']for r in admitted}),'least periods')
    if dest is not None:
        with dest.open('w',newline='') as f:
            writer=csv.writer(f,lineterminator='\n')
            writer.writerow(['source','x','y','colour'])
            writer.writerows(seeds)
if __name__=='__main__':
    assert __debug__
    main(*map(Path,sys.argv[1:]))

