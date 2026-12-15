from joinrows import *
from functools import lru_cache
from collections import Counter
@lru_cache(maxsize=20000)
def possible(parts):
    i=0
    for w in parts:
        i=PREFIX.find(w,i)
        if i<0:return False
        i+=len(w)
    return True
def pair(low,high,box):
    if len(low)+len(high)>68:return
    seen=[[],[]]
    sites=[defaultdict(str)for _ in range(4)]
    def rec(i,j,x,h,y,D):
        box[0]-=1
        if box[0]<=0:raise TimeoutError
        if i==len(low):
            if j!=len(high):return
            for d in sites:
                if not PREFIX.startswith(''.join(d[x]for x in sorted(d))):return
            yield D,tuple(tuple(t)for t in seen)
            return
        for g in ((h+1)%4,(h-1)%4):
            k=y+(1 if g<=1 else -1)
            if k==-1:
                if (x,g)!=low[i+1]:continue
                u,v=low[i+2]if i+2<len(low)else (0,0)
                step=(i+2,j,u+X[v],v,0,D)
            elif k==2:
                if j==len(high):continue
                d=x if j==0 else D
                if (x-d,g)!=high[j]:continue
                u,v=high[j+1]
                step=(i,j+2,u+d+X[v],v,1,d)
            else:step=(i,j,x+X[g],g,k,D)
            line=sites[2*y+x%2]
            line[x]+='R'if(g-h)%4==1 else 'L'
            if possible(tuple(line[a] for a in sorted(line))):
                seen[y].append((x,h,g))
                yield from rec(*step)
                seen[y].pop()
            line[x]=line[x][:-1]
            if not line[x]:del line[x]
    u,h=low[0]
    yield from rec(0,0,u+X[h],h,0,None)
def search(g):
    @lru_cache(None)
    def reach(i):
        if i==-2:return set()
        return {i}.union(*(reach(j)for j,d,r in g[i]))
    pairs=sorted(((len(reach(i)),i,j)for i in g if i!=-1 for j in reach(i)),key=lambda t:(t[1]!=t[2],-len(t[2]),t[0]))
    print('Pairs',len(pairs),flush=True)
    box=[5000000]
    for z,(_,i,j)in enumerate(pairs):
        if z%100==0:print('Pair',z,'budget',box,flush=True)
        hit=next(pair(j,i,box),None)
        if hit is not None:
            print('Cycle',i,j,hit);return
    print('No cycle',box)
if __name__=='__main__':
    g=refine(rows(Path('out/family.csv')))
    search(g)

