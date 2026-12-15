"""Compare full edge supports and gap weights. Check the failed 14-shift prediction."""
import csv,sys,math
from pathlib import Path
from collections import Counter
from bands import A,B,U,load
from prepare import read,write

def compare(out):
    assert __debug__
    path=out/'extension'
    la,ha,a=load(out/'fifteen',A)
    lb,hb,b=load(out/'sixteen',B)
    lu,hu=-118,1391
    u={}
    with (path/'giant-edges.csv').open() as stream:
        for r in csv.DictReader(stream):
            k,t,j=int(r['lower']),r['orientation'],int(r['x_mod'])
            value=int(r['crossings'])
            assert r['word']==U and 0<=j<210 and lu<=k<=hu and t in ('N','W')
            assert int(r['edges'])==int(value>0) and (k,t,j)not in u
            u[k,t,j]=value
    assert len(u)==1510*420 and sum(u.values())==320374420
    assert sum(a.values())==34911892 and sum(b.values())==1769928
    def least(k,d,table):
        for s in range(1,d+1):
            if d%s==0 and all(bool(table[k,t,j])==bool(table[k,t,j%s])
                              for t in ('W','N')for j in range(s,d)):return s
    periods=[]
    for word,tab,low,high,d in [(A,a,la,ha,14),(B,b,lb,hb,14),(U,u,lu,hu,210)]:
        rows=[]
        for k in range(low,high+1):
            empty=sum(not tab[k,t,j]for t in ('W','N')for j in range(d))
            if not empty:continue
            shift=least(k,d,tab)
            rows.append(dict(word=word,gap=k,holes=empty,least_shift=shift))
        assert math.lcm(*(r['least_shift']for r in rows))==d
        assert sum(r['holes']for r in rows)==(1259 if d==210 else 83)
        periods+=rows
    write(path/'gaps-periods.csv',periods)
    # k=x+y, j=-x mod stride in both B and U. Rotate by 180 degrees and
    # translate. The old higher endpoint becomes the new lower endpoint.
    # x'=-x-d, y'=-y+c+d. Thus k'=-k+c-1 and j'=d-j+[W].
    def diff(k,l,d):
        support=weights=0
        for t in ('N','W'):
            for j in range(210):
                y=u[l,t,j]
                x=b[k,t,(d-j+int(t=='W'))%14]
                support+=bool(x)!=bool(y)
                weights+=23*x!=6*y   # B averages 24, U averages 92.
        return support,weights
    data=[]
    for base,start,c,step in [(lb,hu,768,1),(hb,lu,-248,-1)]:
        for d in range(14):
            results=[diff(base+step*i,start-step*i,d)for i in range(494)]
            def run(col):
                return next((i for i,v in enumerate(results)if v[col]),494)
            data.append(dict(gap16=base,gap17=start,d=d,c=c,support_match=run(0),weight_match=run(1)))
    write(path/'alignment.csv',data)
    assert [(r['support_match'],r['weight_match'])for r in data if r['d']==8]==[(492,24),(21,10)]
    # Put 1,016 complete gaps into the middle of B, more precisely between
    # the original 247th and 248th gaps. Then compare all 634,200 slots.
    missing=[]
    for s in range(1510):
        l=lu+s
        if s<247:k=hb-s
        elif s>=247+1016:k=lb+(1509-s)
        else:k=None
        for t in ('N','W'):
            for j in range(210):
                projected=k is None or b[k,t,(8-j+int(t=='W'))%14]>0
                observed=u[l,t,j]>0
                if projected!=observed:
                    assert projected
                    missing.append(dict(gap=l,kind=t,u=j,residue=j%30))
    assert len(missing)==14
    assert [(r['gap'],r['kind'],r['u'])for r in missing]==[(-97,'W',j)for j in range(210)if j%30 in (2,7)]
    write(path/'extra-holes.csv',missing)
    assert sum(v>0 for v in u.values())==15*(28*1510-83)-14==632941
    # The 30-cell pattern appears in several independent visit statistics.
    rows=read(path/'visits-classes.csv')
    sel=[r for r in rows if int(r['visits'])>=18 or (r['level']=='-97'and r['visits']=='3')]
    assert [(r['level'],r['visits'],int(r['classes']),r['least_shift'],r['first_positions'])for r in sel]==[
        ('-97','3',1288,'30','2 7'),('-96','19',644,'30','29'),('-95','22',644,'30','29')]
    physical=read(path/'obstruction.csv')
    assert len(physical)==22 and ''.join(r['turn']for r in physical)==(U*2)[:22]
    assert len(set((r['site_x'],r['site_y'])for r in physical))==1
    assert (int(physical[0]['site_x']),int(physical[0]['site_y']))==(19231,-19326)
    print('Exact check of the failed 14-cell prediction')
    print('634,200 edge slots, 632,941 occupied. 1,245 shared omissions, 14 extra.')
    print('A 30-cell motif at gap -97 combines with the old 14 to force 210.')
    return a,b,u
if __name__=='__main__':
    compare(Path(sys.argv[1]))
