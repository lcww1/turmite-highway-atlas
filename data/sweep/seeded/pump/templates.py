from verify import *
from functools import lru_cache
V,E,digest=load(Path(__file__).with_name('graph.json'))
assert digest==SHA
A=(57,63); B=(60,76)
def shift(word,n):
    if word is None:return
    return [[x-n*(x<=-6),*rest]for x,*rest in word]
def vertex(v,n=0):
    return shift(V[v],n)if v!=-1 else None
def index(w):return V.index(w)
@lru_cache(None)
def paths(a,b,z):
    if z==0:return [()]if a==b else []
    if z<0 or a==-1:return []
    return [(i,*rest)for i,(u,v,g,r)in enumerate(E)if u==a for rest in paths(v,b,z-len(r))]
def side(x):return int(x<=-6)
def ok(i):
    a,b,d,r=E[i]
    if a==0 or b==-1:return False
    for x,h,g in r:
        if not(side(x)==side(x-X[h]-d*(h>=2))==side(x-d*(g<=1))):return False
    try:
        for j in range(2):local(shift(r,j),d,vertex(a,j),vertex(b,j))
    except AssertionError:return False
    return True
def blocks():
    for name,left,right,n in [
            ('L109',(0,),A,109),('L157',(0,),A,157),('A',A,A,32),
            ('M40',A,B,40),('M72',A,B,72),('M104',A,B,104),
            ('B',B,B,32),('R',B,(-1,),147)]:
        for a in left:
            for b in right:
                s=index(vertex(a,1))if name=='B'else a
                t=index(vertex(b,3))if name=='A'else b
                found=paths(s,t,n)
                valid=[p for p in found if name[0]in ('L','R')or all(ok(e)for e in p)]
                assert len(found)==len(valid)
                yield name,a,b,s,t,n,valid
