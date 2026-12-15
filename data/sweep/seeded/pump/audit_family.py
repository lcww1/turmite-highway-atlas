"""Independent exact check of all joins, congruences, choices and end conditions."""
from templates import *

META={
    'L109':(8,2,{33}), 'L157':(12,2,{43}),
    'A':(2,1,{22}), 'M40':(3,2,{30}), 'M72':(5,5,{52,53}),
    'M104':(7,10,{77,84}), 'B':(2,1,{21}), 'R':(12,1,{57})
}
BASE={(168,1),(216,1),(232,5),(280,5)}
def emit_rows(chain):
    anchor=0
    for i,j in chain:
        a,b,d,r=E[i]
        yield anchor,vertex(a,j),vertex(b,j),shift(r,j),d
        anchor+=d

def piece(path,exponent):
    return [(i,exponent)for i in path]

def certify_movable(i):
    a,b,d,row=E[i]
    assert a and b!=-1
    for x,h,g in row:
        for sign in (x-X[h]-d*(h>1),x-d*(g<2)):
            assert side(x)==side(sign)
    # For exponent 2m+p the rank order and parity pairing are determined by p.
    # A forced pair of consecutive x's contributes half their difference.
    # This increases by exactly m if the prior x alone is shifted, else zero.
    terms=[]
    for p in (0,1):
        v=shift(row,p)
        lo=vertex(a,p);hi=vertex(b,p)
        validate_interface(lo);validate_interface(hi)
        _,colours=local(v,d,lo,hi)
        base=slope=0
        for parity in (0,1):
            positions=sorted((x,j)for j,(x,h,g)in enumerate(v)if x%2==parity)
            n=len(positions)
            for r in range(1,n):
                if S[:n-r]==S[r:n]:continue
                assert r<7
                x=positions[r-1][0];y=positions[r][0]
                assert x<=y and (y-x)%2==0
                base+=(y-x)//2
                slope+=side(x)-side(y)
        assert base==len(colours)
        terms.append((base,slope))
    return terms

def certify(dest):
    periods,_,_=census(V,E)
    assert all(periods[p]==n and len(paths(0,-1,p))==n for p,n in BASE)
    print('Base graph multiplicities',sorted(BASE))
    table={};tracks=[];coeff={};moving=set()
    for name,a,b,s,t,n,seq in blocks():
        h,m,costs=META[name]
        assert len(seq)==m and len(set(seq))==m
        table[name,a,b]=seq
        for choice,path in enumerate(seq):
            assert len(path)==h and sum(len(E[i][3])for i in path)==n
            assert E[path[0]][0]==s and E[path[-1]][1]==t
            assert all(E[i][1]==E[j][0]for i,j in zip(path,path[1:]))
            variable=name[0]in 'AMB'
            if variable:
                moving.update(path)
                affine=[certify_movable(i)for i in path]
                b0,b1=(sum(e[p][0]for e in affine)for p in (0,1))
                s0,s1=(sum(e[p][1]for e in affine)for p in (0,1))
                assert b0 in costs and b1==b0+h and s0==s1==2*h
            else:
                b0=sum(len(local(row,d,lo,hi)[1])for _,lo,hi,row,d in emit_rows(piece(path,0)))
                assert b0 in costs
            assert vertex(s)==vertex(a,int(name=='B'))
            assert vertex(t)==vertex(b,3*int(name=='A'))
            assert (name,a,b,choice)not in coeff
            coeff[name,a,b,choice]=b0
            tracks.append([name,a,b,s,t,choice,n,h,b0,h if variable else 0,' '.join(map(str,path))])
    assert len(table)==26 and len(tracks)==86
    assert all(len({k[1:] for k in table if k[0]==name})==n for name,n in
               zip(META,[2,2,4,4,4,4,4,2]))
    print('Variable rows verified at both parities',len(moving),'distinct edges')
    print('Checked',len(tracks),'pieces across',len(table),'endpoint pairs and types')
    print('Base support constants by middle type',[(name,sorted(Counter(v for k,v in coeff.items()if k[0]==name).items()))for name in ('M40','M72','M104')])
    if dest:
        with (dest/'pieces.csv').open('w',newline='')as f:
            out=csv.writer(f,lineterminator='\n')
            out.writerow(['type','symbolic_source','symbolic_target','source','target','choice','period_cost','rows','seed_intercept','seed_slope','edge_numbers'])
            out.writerows(tracks)
    return table,coeff

def multiplicity(k,m):
    return 8*META['M'+str(m)][1]*16**k

def decode(n,p,m,k,choices,coeff):
    # Mixed radix encoding traverses each start, transition and middle choice.
    assert 0<=n<multiplicity(k,m) and p in (0,1)and k>=0
    def pop(radix):
        nonlocal n
        n,rem=divmod(n,radix)
        return rem
    L='L157'if p else'L109'
    a=A[pop(2)]
    chain=piece(choices[L,0,a][pop(2)],0)
    for i in range(k):
        t=A[pop(2)]
        chain+=piece(choices['A',a,t][0],3*i)
        a=t
    b=B[pop(2)]
    M='M'+str(m)
    j=pop(META[M][1]);c=coeff[M,a,b,j]
    chain+=piece(choices[M,a,b][j],3*k)
    for step in reversed(range(3*k)):
        t=B[pop(2)]
        chain+=piece(choices['B',b,t][0],step)
        b=t
    chain+=piece(choices['R',b,-1][0],0)
    r=META[M][0]
    assert n==0 and len(chain)==20+4*p+r+8*k
    return chain,256+48*p+m+128*k,12*k*k+(79+3*r)*k+90+c+10*p

def play(chain,period,expected=None):
    # Decode local cut-normalised coordinates, build an actual finite seed,
    # check full pose and every physical event for two periods on LLRLRRL.
    seed={};top=None;lines=[];peak=0
    for h,(anchor,lo,hi,row,d)in enumerate(emit_rows(chain)):
        assert top==lo
        top=hi
        K,painted=local(row,d,lo,hi)
        peak=max(K,peak)
        for u,c in painted.items():
            x=anchor+u
            seed[x,h-x]=c
        lines.append([(x+anchor,g,q)for x,g,q in row])
    assert top is None and peak==9 and sum(map(len,lines))==period
    if expected is not None:assert len(seed)==expected
    grid=seed.copy()
    x=y=0;d=2;turns=[];u='LLRLRRL'
    for copy in range(2):
        pointers=[0]*len(lines)
        for i in range(period):
            h=x+y
            assert 0<=h<len(lines)
            c=grid.get((x,y),0)
            grid[x,y]=(c+1)%7
            t=u[c];q=(d+(1 if t=='R'else -1))%4
            assert (x+2*copy,d,q)==lines[h][pointers[h]]
            pointers[h]+=1
            if not copy:turns.append(t)
            x+=X[q];y+=(1,0,-1,0)[q];d=q
        assert all(len(r)==p for r,p in zip(lines,pointers))
        assert (x,y,d)==(-2*(copy+1),2*(copy+1),2)
    word=''.join(turns)
    assert word not in (word*2)[1:-1]
    return word,seed

def main(dest):
    choices,coeff=certify(dest)
    for p,n in sorted(BASE):
        turns={play(piece(path,0),p)[0]for path in paths(0,-1,p)}
        assert len(turns)==n
    for k in (0,1,2,9):
        count=0
        for p in (0,1):
            for m in (40,72,104):
                bound=multiplicity(k,m)
                turns=set()
                for choice in range(bound)if k<2 else (0,bound//2,bound-1):
                    word,s=play(*decode(choice,p,m,k,choices,coeff))
                    assert word not in turns
                    turns.add(word);count+=1
        print('Direct two-period simulations with k',k,'passed',count)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    main(Path(sys.argv[1])if len(sys.argv)>1 else None)

