"""Enumerate the blank turn histories up to a deadline. A leaf is
stored by its cyclic read prefix. The suffix can be completed freely."""
from pathlib import Path
import sys,hashlib,itertools
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'realisation'))
import target

def first(n):return {5:1034,6:2112}.get(n,268*n-231)
def second(n,turn):
    if n<7:raise ValueError('requires reference 7 or higher')
    return 372*n-279 if turn=='L' else 288*n-235
def leaves(n,U,follow=None):
    if n<5 or U<0:raise ValueError('invalid reference or horizon')
    root=target.prefix(n)
    limit=len(root)+max(0,U-first(n)+3)//4
    stack=[(root,0,0,0,0,{})]
    while stack:
        s,t,x,y,h,g=stack.pop()
        while t<U:
            j=g.get((x,y),0)
            if j==len(s):
                assert j<limit
                if n>=7 and j>len(root):
                    when=second(n,s[len(root)])
                    assert j<len(root)+1+max(0,U-when+3)//4
                    if j==len(root)+1:assert t==when
                if follow is None:
                    stack.append((s+'R',t,x,y,h,g.copy()))
                    s+='L'
                else:s+=follow[j%len(follow)]
            g[x,y]=j+1
            h=(h+(1 if s[j]=='R'else -1))%4
            x+=target.D[h][0];y+=target.D[h][1];t+=1
        yield s,x,y,h,g

def straightforward(w,T):
    # Independent heading update using complex positions.
    p=0j;h=1j;g={};turns=bytearray(T)
    for i in range(T):
        j=g.get(p,0)
        g[p]=j+1
        if w[j%len(w)]=='R':h*=-1j;turns[i]=1
        else:h*=1j
        p+=h
    return bytes(turns),p,h

def check(n,extra):
    T=first(n)+extra
    root=target.prefix(n);d=(extra+3)//4
    sols={}
    nodes=0
    for w,x,y,h,g in leaves(n,T):
        actions,p,z=straightforward(w,T)
        assert p==complex(x,y) and z==(1j,1,-1j,-1)[h]
        assert actions not in sols
        sols[actions]=w
        nodes+=1<<(d+len(root)-len(w))
    assert nodes==2**d
    for bits in itertools.product('LR',repeat=d):
        full=root+''.join(bits)
        actions,_,_=straightforward(full,T)
        assert full.startswith(sols[actions])
    return dict(n=n,moves=T,free=d,full_words=2**d,histories=len(sols),
        min_extra=min(map(len,sols.values()))-len(root),max_extra=max(map(len,sols.values()))-len(root),
        sha256=hashlib.sha256(''.join(s+'\n'for s in sorted(sols.values())).encode()).hexdigest())

def recorded(r):
    w=r['rule'];n=int(r['n']);T=int(r['time'])
    (s,x,y,h,g),=leaves(n,T,w)
    assert (x,y,h)==tuple(int(r[k])for k in ['x','y','heading'])
    assert len(s)==max(int(r['peak']),len(target.prefix(n)))==max(g.values())
    assert s==target.cycle(w,len(s))
    assert target.matches(g,x,y,h,target.history(n,tuple(int(r[a]) for a in 'abc')))
    return s

if __name__=='__main__':
    assert __debug__
    if sys.argv[1]=='compare':
        from ledger import write
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(4) as pool:
            data=list(pool.map(check,range(5,17),[48]*12))
        write(Path(sys.argv[2]),data)
    else:
        n,T=map(int,sys.argv[1:])
        for s,x,y,h,_ in leaves(n,T):print(s,x,y,h)
