"""Four ways to load one target. Route every return with a finite exterior seed."""
import json,sys
from collections import Counter,deque,defaultdict
from pathlib import Path
BASE=Path(__file__).resolve().parent
sys.path[:0]=[str(BASE.parent/p)for p in ('period-652','period-572','realisation')]
from boundary import P,turn,simulate,target,approach,trips
def programs():
    return json.loads((BASE/'programs.json').read_text())
def schedule(n,d,code,plans):
    target.key(n,d)
    if d[2]>=n-2:raise ValueError('Use the other phase')
    calls=''
    for z,v in plans[code]:
        if isinstance(v[0],list):calls+=z
        else:
            k=sum(a*b for a,b in zip(v,(1,n-5,*d),strict=True))
            assert k>=0
            calls+=z*k
    g,arr=simulate(n,calls)
    assert g==approach.history(n,d)
    assert len(calls)==12*n-11+2*sum(map(int,code))
    assert (calls.count('F'),calls.count('G'))==tuple(n-1+2*int(j)for j in code)
    return calls,arr
def routes(o):
    q=deque([(o,'')])
    seen={o}
    ans={}
    while q and len(ans)<8:
        p,s=q.popleft()
        for t in 'LR':
            r=turn(p,t)
            if r in P.values():ans.setdefault(r,s+t)
            if r not in seen and not target.zone(*r[:2]) and len(s)<40:
                q.append((r,s+t))
                seen.add(r)
    return ans
def pathmap():
    exits={q for _,q in __import__('boundary').build(5,(0,0,0))}
    return {(o,k):s for o in exits for k,s in routes(o).items()}
def instruction(n,d,code,plans,paths):
    calls,arr=schedule(n,d,code,plans)
    first=P[calls[0]]
    letter=defaultdict(str)
    trace=''
    for (z,t,o),k in zip(arr,calls[1:]+'H',strict=True):
        r=paths[o,P[k]]
        trace+=t+r
        for u in r:
            assert not target.zone(*o[:2])
            letter[o[:2]]+=u
            o=turn(o,u)
        assert o==P[k]
    return first,dict(letter),trace

def compile_seeds(n,jobs):
    """A single primitive word for one or more preparations at fixed n."""
    w=target.prefix(n)
    cases=[]
    for start,letter,trace in jobs:
        seed={}
        for p,v in sorted(letter.items()):
            assert not target.zone(*p)
            seed[p]=len(w)
            w+=v
        cases.append((start,seed,trace))
    if target.repeated(w):w+='R'
    assert not target.repeated(w)
    return w,cases

def replay(n,d,word,case):
    p,seed,trace=case
    g=Counter(seed)
    def walk(turns):
        nonlocal p
        for expected in turns:
            q=p[:2]
            t=word[g[q]%len(word)]
            assert t==expected
            g[q]+=1
            p=turn(p,t)
    walk(trace)
    assert p==P['H']
    def field():return Counter({q:z for q,z in g.items() if target.zone(*q)})
    assert field()==approach.history(n,d)
    tail=approach.last(n,d)[1]
    walk(tail)
    assert p==(0,0,1)
    assert field()==approach.history(n,d,'full')
    return len(trace)+len(tail)

def prepare(n,d,codes=None):
    plans=programs()
    paths=pathmap()
    if d[2]==n-2:d=target.flip(n,d)
    codes=codes or list(plans)
    jobs=[instruction(n,d,z,plans,paths) for z in codes]
    word,cases=compile_seeds(n,jobs)
    for code,case in zip(codes,cases,strict=True):
        t=replay(n,d,word,case)
        p,seed,trace=case
        calls,_=schedule(n,d,code,plans)
        yield dict(n=n,split=d,choice=code,calls=calls,word=word,pose=p,
            seed=[[x,y,k]for (x,y),k in sorted(seed.items())],earlier=len(trace),entrance=t)

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description='Compile a single word and four exterior seeds. Headings 0–3 are N, E, S, W.')
    parser.add_argument('n',type=int)
    parser.add_argument('split',type=int,nargs=3)
    args=parser.parse_args()
    print(json.dumps(list(prepare(args.n,tuple(args.split))),indent=2))
