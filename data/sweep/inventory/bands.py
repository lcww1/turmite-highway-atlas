"""Exact comparisons of transverse support and multiplicity for the long relatives."""
from prepare import read,write
from pathlib import Path
import sys
import collections
A="LLRLRRLRRRLLLLL"
B=A+'L'
U=B+'L'
def load(folder,w):
    rows=[r for r in read(folder/'giant-edges.csv') if r['word']==w]
    table={(int(r['lower']),r['orientation'],int(r['x_mod'])):int(r['crossings']) for r in rows}
    lo,hi=min(r[0] for r in table),max(r[0] for r in table)
    width=hi-lo+1
    assert len(table)==len(rows)==28*width
    assert all((r['edges']=='1')==(int(r['crossings'])>0) for r in rows)
    return lo,hi,table
def first():
    # Physical coordinates and clocks from blank, before a turn.
    x=y=h=0; counts=collections.Counter()
    raw=[]
    for t in range(149):
        i=counts[x,y]
        a,b=i%len(A),i%len(B)
        raw.append(dict(t=t,x=x,y=y,incoming=h,departures=i,read15=a,read16=b,turn15=A[a],turn16=B[b]))
        if A[a]!=B[b]:
            assert (t,x,y,h,i,a,b)==(148,0,0,0,17,2,1)
            break
        counts[x,y]+=1
        h=(h+(1 if A[a]=='R' else -1))%4
        x+=(0,1,0,-1)[h];y+=(1,0,-1,0)[h]
    assert [r['t'] for r in raw if r['read15']!=r['read16']][0]==140
    assert raw[140]==dict(t=140,x=0,y=0,incoming=0,departures=15,read15=0,read16=15,turn15='L',turn16='L')
    return raw
def compare(atlas,out):
    la,ha,a=load(out/'fifteen',A)
    lb,hb,b=load(out/'sixteen',B)
    assert (la,ha,lb,hb)==(-775,-52,-624,-131)
    for key,w,table in [('fifteen',A,a),('sixteen',B,b)]:
        source={int(r['lower']):int(r['crossings'])for r in read(atlas/'data'/key/'crossings.csv') if r['rule']==w}
        sums=collections.Counter()
        for (k,t,j),count in table.items():sums[k]+=count
        assert source==dict(sums)
    def holes(table):
        return collections.Counter(k for (k,t,j),v in table.items() if v==0)
    for low,high,table in [(la,ha,a),(lb,hb,b)]:
        assert holes(table)=={low:24,low+1:22,low+2:8,low+3:6,low+5:2,high-1:7,high:14}
    # Grid coordinates (u,v) = (x,y) for A and (-x,y) for B.
    # An edge is indexed by the endpoint on the lower level of v-u.
    # Clockwise rotation (x,y)->(y,-x) interchanges N/W in this frame.
    def diffs(k,l,c):
        support=mass=0
        for t in ('N','W'):
            for j in range(14):
                start=a[k,t,j]
                end=b[l,('W' if t=='N'else 'N'),(c-j-k)%14]
                support+=bool(start)!=bool(end)
                mass+=start!=13*end
        return support,mass
    records=[]
    for side in ['low','high']:
        for offset in range(14):
            controls=[]
            for i in range(hi_count:=hb-lb+1):
                k,l=(la+i,lb+i) if side=='low' else (ha-i,hb-i)
                controls.append(diffs(k,l,offset))
            def first_bad(j):
                return next((i for i,x in enumerate(controls) if x[j]),hi_count)
            records.append(dict(side=side,c=offset,matching_support=first_bad(0),matching_weights=first_bad(1)))
    print('Most consecutive weighted matches from each margin')
    for side in ['low','high']:
        candidates=[r for r in records if r['side']==side]
        best=max(r['matching_weights'] for r in candidates)
        print(side,best,[r['c'] for r in candidates if r['matching_weights']==best])
    assert max(r['matching_weights'] for r in records if r['side']=='low')==32
    assert max(r['matching_weights'] for r in records if r['side']=='high')==10
    assert diffs(la+32,lb+32,7)[1]>0 and diffs(ha-10,hb-10,0)[1]>0
    assert next(r for r in records if r['c']==0 and r['side']=='low')['matching_weights']==22
    assert next(r for r in records if r['c']==7 and r['side']=='low')['matching_weights']==32
    assert next(r for r in records if r['c']==0 and r['side']=='high')['matching_weights']==10
    blank=[i for i in range(la+6,ha-1) if all(a[i,t,j] for t in ['N','W'] for j in range(14))]
    assert len(blank)==716
    # Every contiguous excision at these offsets works with the same two translations.
    low=[diffs(la+i,lb+i,0)[0] for i in range(494)]
    high=[diffs(ha-493+i,hb-493+i,0)[0] for i in range(494)]
    valid=[k for k in range(495) if not any(low[:k]) and not any(high[k:])]
    assert valid==list(range(6,493))
    print("Valid cuts for fixed alignment",len(valid))
    masks=[]
    # Delete 230 whole bands after the first six. Any cut that stays in the
    # dense region may work; use one explicit cut preserving the physical edges.
    for l in range(lb,hb+1):
        s=151 if l<lb+6 else -79
        k=l-s
        assert diffs(k,l,0)[0]==0
        for t in ['N','W']:
            for j in range(14):
                dest='W' if t=='N'else 'N';pos=(-j-k)%14
                if not a[k,t,j]:
                    masks.append(dict(level15=k,kind15=t,xmod15=j,level16=l,kind16=dest,u16=pos))
    assert len(masks)==83 and sum(holes(a).values())==sum(holes(b).values())==83
    assert sum(1 for v in a.values() if v)-sum(1 for v in b.values() if v)==230*28
    print('A to B: (x,y) maps to (y,-x+151) at low end and (y,-x-79) at high end')
    print('Transparent edge classes per 14-cell translation',len(masks), 'absent at both margins combined')
    write(out/'gaps.csv',masks)
    write(out/'alignment.csv',records)
    write(out/'first-reads.csv',first())
    return la,ha,lb,hb,a,b
if __name__=='__main__':
    assert __debug__
    compare(*map(Path,sys.argv[1:]))
