"""Recombine diagonal lines of already checked paths."""
from pathlib import Path
from functools import lru_cache
from collections import defaultdict,Counter
from family import X,Y,rows
import sys
def trace(s,h=0):
    x=y=0;states=[(x,y,h)]
    for c in s:
        h=(h+(1 if c=='R'else -1))%4
        x+=X[h];y+=Y[h]
        states.append((x,y,h))
    return states
def prepare(s):
    for h in range(4):
        a=trace(s,h)
        if a[-1][:2]!=(-2,2):continue
        low=min(x+y for x,y,h in a)
        for i,(x,y,g)in enumerate(a[:-1]):
            if x+y==low:yield s[i:]+s[:i],g
        return
    raise ValueError('Expected diagonal drift 2')
def lines(s,h):
    a=trace(s,h);exits=defaultdict(list);arrivals=defaultdict(list)
    for (x,y,d),(p,q,g)in zip(a,a[1:]):
        exits[min(x+y,p+q)].append((x,g))
        arrivals[x+y].append((x,d,g))
    start=0;lower=-1
    for k in range(len(arrivals)):
        row=tuple((x-start,d,g)for x,d,g in arrivals[k])
        if k in exits:
            edge=exits[k]
            anchor=edge[0][0]
            signature=tuple((x-anchor,g)for x,g in edge)
        else:signature=-2;anchor=start
        yield lower,signature,anchor-start,row
        lower=signature;start=anchor
def graph(table,mode):
    links=defaultdict(dict)
    for r in table:
        if r['required']!='9':continue
        for j,(s,h)in enumerate(prepare(r['turns'])):
            for k,(low,high,delta,row)in enumerate(lines(s,h)):
                links[low].setdefault((high,delta,row),(r['source'],j,k))
            if mode==1:break
    return links
def stats(g):
    trail=[]
    @lru_cache(None)
    def count(i):
        if i in trail:raise ValueError('Cycle length '+str(len(trail)-trail.index(i)))
        if i==-2:return 1
        trail.append(i);n=sum(count(j)for j,c,row in g[i]);trail.pop()
        return n
    print(len(g)-1,'interfaces,',sum(map(len,g.values())),'transitions,',count(-1),'chains')
    return count(-1)
def enumerate_chains(g):
    buf=[]
    def rec(i):
        if i==-2:
            yield tuple(buf)
            return
        for (n,delta,row),ref in g[i].items():
            buf.append((delta,row,ref))
            yield from rec(n)
            buf.pop()
    yield from rec(-1)
def build(chain):
    # Construct a single walk by consuming the ordered departures of each row.
    x=y=0;h=chain[0][1][0][1];initial=h
    anchor=0;fields=[];n=0
    for delta,row,ref in chain:
        fields.append([(x+anchor,d,g)for x,d,g in row])
        anchor+=delta;n+=len(row)
    used=[0]*len(fields)
    turns=[]
    for _ in range(n):
        k=x+y
        assert 0<=k<len(fields)
        a,d,g=fields[k][used[k]];used[k]+=1
        assert x==a and d==h and (g-h)%2==1
        turns.append('R'if(g-h)%4==1 else 'L')
        x+=X[g];y+=Y[g];h=g
    assert (x,y,h)==(-2,2,initial)
    assert all(len(row)==v for row,v in zip(fields,used))
    return ''.join(turns)
def identify(s):
    # Lexicographically first cyclic rotation. Byte/string equality only.
    return min(s[i:]+s[:i]for i in range(len(s)))

def certify(s):
    # Geometry, all strict period divisors and every local history from scratch.
    from family import PREFIX
    s,h=next(prepare(s))
    p=len(s);states=trace(s,h)
    assert states[-1]==(-2,2,h)
    moves=bytes(g for _,_,g in states[1:])
    assert moves not in (moves*2)[1:-1]
    rays=defaultdict(list)
    for t,(x,y,d) in enumerate(states[:-1]):
        q,r=divmod(-x,2)
        rays[x+y,r].append((t-p*q,t,q))
    assert max(map(len,rays.values()))==9
    delta=[0]*p
    cost=0
    for line in rays.values():
        line.sort()
        n=len(line)
        assert ''.join(s[t]for _,t,q in line)==PREFIX[:n]
        for i,(_,t,q) in enumerate(line):
            forced=PREFIX[:n-i]!=PREFIX[i:n]
            nxt=PREFIX[:n-i-1]!=PREFIX[i+1:n]
            if i>0 and forced:cost+=line[i-1][2]-q
            delta[t]=int(nxt)-int(forced)
    prices=[]
    for change in delta:
        prices.append(cost)
        cost+=change
    assert prices[0]==cost
    phase=prices.index(min(prices));a,b,d=states[phase]
    def orient(x,y):
        for _ in range(d):x,y=-y,x
        return x,y
    drift=orient(-2,2)
    seed={}
    for (level,r),line in rays.items():
        n=len(line)
        prev=None
        for i,(_,t,q)in enumerate(line):
            q+=int(t<phase)
            if prev is not None:
                assert prev>=q
                if PREFIX[:n-i]!=PREFIX[i:n]:
                    for v in range(q,prev):
                        x=-2*v-r
                        assert 0<i<7
                        seed[orient(x-a,level-x-b)]=i
            prev=q
    assert len(seed)==min(prices)
    return s,phase,drift,seed,prices

def run(out,dest,deep=False):
    import csv
    from family import PREFIX,play,verify
    table=rows(out/'family.csv')
    prior={identify(r['turns']):r['source']for r in table if r['required']=='9'}
    assert len(prior)==81
    g=graph(table,1)
    n=stats(g)
    assert n==3568 and stats(graph(table,3))==3*n
    seen=set();periods=Counter();found=draws=0
    dest.mkdir()
    with (dest/'orders.csv').open('w',newline='')as f,(dest/'recipes.csv').open('w',newline='')as r,(dest/'lines.csv').open('w',newline='')as z:
        scores=csv.writer(f,lineterminator='\n')
        scores.writerow(['id','source_if_preexisting','period','phase','min_seed','max_seed','ties','dx','dy'])
        recipes=csv.writer(r,lineterminator='\n');recipes.writerow(['id','line_ids'])
        orig=csv.writer(z,lineterminator='\n');orig.writerow(['line_id','source','cut_rank','level'])
        index={}
        largest=smallest=None
        samples=[]
        for route,chain in enumerate(enumerate_chains(g),1):
            refs=[]
            for _,_,ref in chain:
                if ref not in index:
                    index[ref]=len(index)+1
                    orig.writerow([index[ref],*ref])
                refs.append(index[ref])
            recipes.writerow([route,' '.join(map(str,refs))])
            order=build(chain)
            key=identify(order)
            assert key not in seen
            seen.add(key);periods[len(order)]+=1
            source=prior.get(key,'')
            found+=int(bool(source))
            s,j,drift,seed,prices=certify(order)
            cycle=s[j:]+s[:j]
            k=len(seed)
            for word in (PREFIX[:7],PREFIX[:8],PREFIX[:9]):
                pose,_=play(cycle,seed,word,2*len(s))
                assert pose==(*[2*c for c in drift],0)
            scores.writerow([route,source,len(s),j,k,max(prices),prices.count(k),*drift])
            record=dict(id='derived-'+str(route),source=PREFIX[:7],period=len(s),required=9,phase=j,minimum=k,ties=prices.count(k),
                        maximum=max(prices),dx=drift[0],dy=drift[1],turns=s)
            if deep:assert verify(record)==(cycle,seed,drift,9)
            if not source:
                if largest is None or len(s)>largest['period']:largest=record
                if smallest is None or len(s)<smallest['period']:smallest=record
                if len(samples)<3 and len(s)in (644,808,856)and len(s)not in [r['period']for r in samples]:samples.append(record)
        assert len(seen)==n and found==81 and len(periods)==60
        assert min(periods)==168 and max(periods)==1240
    with (dest/'periods.csv').open('w',newline='')as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(['period','orders','original','assembled'])
        for p,t in sorted(periods.items()):
            original=sum(len(k)==p for k in prior)
            writer.writerow([p,t,original,t-original])
    with (dest/'examples.csv').open('w',newline='')as f:
        examples=[smallest]+samples+[largest]
        writer=csv.DictWriter(f,fieldnames=examples[0].keys(),lineterminator='\n')
        writer.writeheader()
        for record in examples:
            verify(record)
            writer.writerow(record)
    print(n,'ordered paths,',found,'already in the input',len(periods),'periods')
    print('Range',min(periods),max(periods),'most frequent',periods.most_common(5))
if __name__=='__main__':
    assert __debug__
    run(Path(sys.argv[1]),Path(sys.argv[2]),'--deep'in sys.argv)

