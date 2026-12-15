from splice import *
from family import PREFIX

def joins(low,high):
    if len(low)+len(high)>36:return
    seen=[]
    def rec(i,j,x,h,D):
        if i==len(low):
            if j!=len(high):return
            for parity in (0,1):
                line=[(a,u,'R' if (g-r)%4==1 else 'L')for u,(a,r,g)in enumerate(seen) if a%2==parity]
                if len(line)>9 or not PREFIX.startswith(''.join(c for a,u,c in sorted(line))):return
            yield high,D,tuple(seen)
            return
        a,g=low[i+1]
        if x==a and (h-g)%2==1:
            seen.append((x,h,g))
            u,v=low[i+2]if i+2<len(low)else (0,0)
            yield from rec(i+2,j,u+X[v],v,D)
            seen.pop()
        if j<len(high):
            a,g=high[j]
            d=D if j else x
            if x==a+d and (h-g)%2==1:
                seen.append((x,h,g))
                u,v=high[j+1]
                yield from rec(i,j+2,d+u+X[v],v,d)
                seen.pop()
    u,h=low[0]
    yield from rec(0,0,u+X[h],h,None)
def refine(table):
    g=graph(table,1)
    nodes=[n for n in g if n!=-1]
    add=0
    for start in nodes:
        old=set()
        for end in nodes:
            for t in joins(start,end):
                old.add(t)
                if t not in g[start]:
                    g[start][t]=('new',0,0)
                    add+=1
        assert all(e==-2 or (e,d,row)in old for e,d,row in g[start])
    print('Added',add)
    return g
def expand(table,dest,work):
    import csv
    g=refine(table)
    assert stats(g)==79546
    # Materialise every cyclic turn order for an independent checker. An
    # origin flag only indicates whether one of the 48 extra rows was used.
    hist=Counter()
    with work.open('w')as stream:
        for i,path in enumerate(enumerate_chains(g),1):
            s=build(path)
            h=path[0][1][0][1]
            synthetic=int(any(ref[0]=='new'for d,r,ref in path))
            print(i,synthetic,h,s,file=stream)
            hist[len(s),synthetic]+=1
    with dest.open('w',newline='')as stream:
        writer=csv.writer(stream,lineterminator='\n')
        writer.writerow(['period','splice','extra','total'])
        for n in sorted({n for n,b in hist}):
            a=hist[n,0];b=hist[n,1];writer.writerow([n,a,b,a+b])
    print('Distinct generator lengths',len({n for n,b in hist}))
if __name__=='__main__':
    assert __debug__
    out,work=map(Path,sys.argv[1:])
    expand(rows(out/'family.csv'),out/'spliced/extended.csv',work/'all-orders.txt')
