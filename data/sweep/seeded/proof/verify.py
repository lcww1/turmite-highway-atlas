#!/usr/bin/env python3
"""Finite graph audit. No archives, generator or external packages required."""
from pathlib import Path
from collections import Counter, defaultdict, deque
import sys, json, csv, hashlib

X = [0,1,0,-1]
S = 'LLRLRRLLL'
SHA = 'efd5765c7f311c22677182449a40fcc854bac1c8743459a9c72074ea92ad7f41'

def validate_interface(v):
    assert v and len(v)%2==0 and v[0][0]==0
    for i,(x,g) in enumerate(v):
        assert type(x) is int and type(g) is int and g in range(4) and g//2==i%2

def local(row,delta,lower,upper):
    # Reconstruct the two chronological crossings from every arrival/departure.
    # A jump above must be followed by a return from above. The bottom cut
    # starts at (0,0) heading south, then ends with a special arrival.
    assert row and type(delta) is int
    low=[]; high=[]; arrival_up=True
    for i,(x,d,g) in enumerate(row):
        assert all(type(t) is int for t in (x,d,g))
        assert d in range(4) and g in range(4) and (g-d)%2==1
        if lower is None and i==0:
            assert (x,d)==(0,2)
        else:
            assert (d<2)==arrival_up
            if d<2:low.append([x-X[d],d])
            else:high.append([x-X[d]-delta,d])
        if g<2:high.append([x-delta,g])
        else:low.append([x,g])
        arrival_up=(g>=2)
    if lower is None:
        assert not arrival_up
        high.append([-2-delta,2])
        assert [x for x,d,g in row]==[0,0,1]
    else:assert arrival_up
    assert low==(lower or []) and high==(upper or [])
    if upper is None:assert delta==0
    assert len(row)*2==len(low)+len(high)
    # Each parity class visits a physical site in ascending generating x,
    # breaking ties by time. Materialise all nontrivial physical suffixes.
    peak=0; painted={}
    for r in (0,1):
        pts=sorted((x,i,'R' if (g-d)%4==1 else 'L')
                   for i,(x,d,g) in enumerate(row) if x%2==r)
        text=''.join(c for x,i,c in pts)
        assert S.startswith(text)
        peak=max(peak,len(pts))
        for i in range(1,len(pts)):
            if S.startswith(text[i:]):continue
            for x in range(pts[i-1][0]+2,pts[i][0]+1,2):
                assert 0<i<7 and S[i:i+len(text[i:])]==text[i:]
                assert x not in painted
                painted[x]=i
    return peak,painted

def load(file):
    raw=Path(file).read_bytes()
    vertices,edges=json.loads(raw)
    return vertices,edges,hashlib.sha256(raw).hexdigest()

def inspect(vertices,edges):
    assert vertices[0] is None and len(vertices)==529
    interfaces={-1:None, **dict(enumerate(vertices))}
    signatures=set()
    for a in vertices[1:]:
        validate_interface(a)
        key=tuple(map(tuple,a))
        assert key not in signatures
        signatures.add(key)
    pairs=set();incident=defaultdict(list);incoming=Counter()
    for i,(a,b,delta,row) in enumerate(edges):
        assert type(a)is int and type(b)is int
        assert a in interfaces and b in interfaces and a!=-1 and b!=0
        assert (a,b)not in pairs
        pairs.add((a,b))
        K,seed=local(row,delta,interfaces[a],interfaces[b])
        incident[a].append((b,i,K,len(seed)))
        incoming[b]+=1
    assert len(incident[0])==incoming[-1]==1
    assert len(pairs)==877
    # No missing, dead or cyclic components are permitted.
    assert set(incident)==set(range(529))
    assert set(incoming)==set(range(1,529))|{-1}
    todo=deque([0]);top=[]
    while todo:
        u=todo.popleft();top.append(u)
        for v,_,_,_ in incident[u]:
            incoming[v]-=1
            if incoming[v]==0:todo.append(v)
    assert len(top)==530 and top[-1]==-1
    return incident,top

def census(V,E):
    adj,top=inspect(V,E)
    # Forward multisets weighted by row lengths, levels and fixed-cut supports.
    # Track the required prefix separately.
    dist=defaultdict(Counter);visited=Counter()
    dist[0][0,0]=1;visited[0]=1
    height=defaultdict(Counter);height[0][0]=1
    paint=defaultdict(Counter);paint[0][0]=1
    for u in top[:-1]:
        for v,i,k,c in adj[u]:
            visited[v]+=visited[u]
            for (n,h),t in dist[u].items():dist[v][n+len(E[i][3]),max(k,h)]+=t
            for n,t in height[u].items():height[v][n+1]+=t
            for n,t in paint[u].items():paint[v][n+c]+=t
    paths=visited[-1]
    assert all(k==9 for n,k in dist[-1])
    periods={n:m for (n,k),m in dist[-1].items()}
    assert 0<paths<2**32
    # Recount in the opposite direction from vertex signatures alone.
    # One move is one boundary crossing. All coefficients fit a 32-bit digit.
    packed={-1:1};suffix=Counter({-1:1})
    for u in reversed(top[:-1]):
        suffix[u]=sum(suffix[v]for v,i,k,c in adj[u])
        packed[u]=sum(packed[v]for v,i,k,c in adj[u])<<(32*len(V[u]or []))
    assert packed[0]==sum(t<<(32*n)for n,t in periods.items())
    assert suffix[0]==paths==sum(periods.values())==sum(paint[-1].values())==sum(height[-1].values())
    assert sum(len(V[u])*visited[u]*suffix[u] for u in top[1:-1])==sum(n*m for n,m in periods.items())
    return periods,height[-1],paint[-1]

def audit(file,dest=None):
    V,E,sha=load(file)
    periods,height,paint=census(V,E)
    print('Graph SHA-256',sha)
    assert sha==SHA
    for title,c in [('period',periods),('rows',height),('bottom_seed',paint)]:
        print(title,'values',len(c),'min',min(c),'max',max(c),'paths',sum(c.values()),'weighted sum',sum(k*v for k,v in c.items()))
        if dest is not None:
            with (Path(dest)/(title+'.csv')).open('w',newline='')as f:
                out=csv.writer(f,lineterminator='\n')
                out.writerow([title,'paths'])
                out.writerows(sorted(c.items()))
    print('Most frequent',Counter(periods).most_common(4))
    print('Absent periods 548 and 1252',548 not in periods and 1252 not in periods)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    audit(*sys.argv[1:])

