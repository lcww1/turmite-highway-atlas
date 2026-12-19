"""Connected components under successive first-return exchanges, within a sampled cohort."""
from collections import Counter,defaultdict
from pathlib import Path
from ledger1292 import table,write
import sys
class Blocks:
    def __init__(self,data):
        self.reps=list(range(len(data)))
    def get(self,i):
        while self.reps[i]!=i:i=self.reps[i]
        return i
    def join(self,i,j):
        a,b=sorted([self.get(i),self.get(j)])
        self.reps[b]=a

def components(n,data,ps,ws):
    state=Blocks(data)
    swap=Blocks(data)
    series=Blocks(data)
    by=defaultdict(list)
    stats=Counter()
    links=Counter()
    for r in ws:
        i,j,k=[int(r[x])for x in ('left','right','rank')]
        by[i,j].append(r)
        u,v=[(data[x]['rule']*3)[k:k+3]for x in [i,j]]
        assert len(u)==len(v)==3 and u[0]!=v[0]
        assert (u[1]==v[1])==(u[2]!=v[2])
    for p in ps:
        i,j,same,first,k,failed=[int(p[t])for t in ('left','right','same','first','swaps','failed')]
        assert k==len(by[i,j])
        if same:state.join(i,j)
        if failed<0 and first>=0:
            assert same and k
            series.join(i,j)
            if k==1:swap.join(i,j)
            stats[k]+=1
            for r in by[i,j]:
                rank=int(r['rank'])
                u,v=sorted((data[x]['rule']*3)[rank:rank+3] for x in [i,j])
                links[u,v]+=1
    for p in ps:
        i,j,same=[int(p[t])for t in ('left','right','same')]
        assert (state.get(i)==state.get(j))==bool(same)
    out=[]
    for i,q in enumerate(data):
        assert int(q['id'])==i
        j=int(q['phase'])
        out.append(dict(id=i,order=min(j,(n-4)*(n-3)*(n-1)-1-j),group=q['group'],
            tape=state.get(i),one=swap.get(i),sequence=series.get(i)))
    print(n,'pairs',len(ps),'explained',sum(stats.values()),stats,'turns',links)
    for field in ('tape','one','sequence'):
        cnt=Counter(int(r[field])for r in out)
        print(field,'components',sum(k>1 for k in cnt.values()),'linked pairs',sum(k*(k-1)//2 for k in cnt.values()),'largest',cnt.most_common(3))
    return out
if __name__=='__main__':
    for n in sys.argv[1:]:
        d=Path('work/site')
        write(d/f'classes{n}.csv',components(int(n),*(table(d/f'{key}{n}.csv')for key in ('groups','pairs','walks'))))
