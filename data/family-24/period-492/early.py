"""Explore every assignment of every rank actually reached by the horizon.

At an unassigned rank, both choices are taken. A leaf stands for all
continuations of its prefix, including every shorter cyclic spelling that
agrees through this prefix. No finite rectangle or counter cap is used.
"""
from collections import Counter
import csv,sys,hashlib
from pathlib import Path
import targets
import target


def run(n,end):
    assert n>=5 and end>=0
    start={5:1034,6:2112}.get(n,268*n-231)
    base=target.prefix(n)
    width=(max(0,end-start)+3)//4
    g=Counter()
    hists={d:target.history(n,d) for d in targets.splits(n)}
    leaves=Counter()
    visited=0
    landed=[]
    first={}
    probes=0
    hashed=hashlib.sha256()
    tape=[]
    def branch(s,x,y,h,t):
        nonlocal visited,probes
        root=len(tape)
        while True:
            i=g[x,y]
            if i==n-2:
                u,v=target.D[h]
                def read(a,b):return g[x+a*u-b*v,y+a*v+b*u]
                if read(-3,-4)==5*n-1:
                    d=(4*n-6-read(-4,-3),4*n-5-read(-2,-5),n-2-read(3,-3))
                    if d in hists:
                        probes+=1
                        if target.matches(g,x,y,h,hists[d]):
                            landed.append((t,s,x,y,h,d))
            if t==end:
                leaves[len(s)-len(base)]+=1
                hashed.update((s+"\n").encode())
                break
            if i==len(s):
                j=len(s)-len(base)
                first[j]=min(first.get(j,t),t)
                assert j<width and t>=start+4*j
                for letter in 'LR':
                    branch(s+letter,x,y,h,t)
                break
            visited+=1
            tape.append((x,y))
            g[x,y]+=1
            h=(h+(1 if s[i]=='R' else 3))%4
            dx,dy=target.D[h]
            x+=dx
            y+=dy
            t+=1
        while len(tape)>root:
            g[tape.pop()]-=1
    branch(base,0,0,0,0)
    assert not tape and not any(g.values())
    peak=max(leaves)
    assert sum(num<<(peak-k) for k,num in leaves.items())==1<<peak
    assert not first or first[0]==start
    return dict(n=n,horizon=end,first_free=start,clock_bound=width,free_peak=peak,
                leaves=sum(leaves.values()),moves=visited,probes=probes,entries=len(landed),
                first_reads=' '.join(str(first[k]) for k in range(peak)),
                counts=' '.join(str(leaves[k]) for k in range(peak+1)),digest=hashed.hexdigest())

if __name__=='__main__':
    assert __debug__
    for pair in sys.argv[1:]:print(run(*map(int,pair.split(','))),flush=True)
