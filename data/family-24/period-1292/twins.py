"""Build exact endpoint groups and compare every pair in each group."""
from pathlib import Path
from collections import defaultdict,Counter
import csv,itertools,sys,subprocess
from ledger1292 import table,write
def groups(raw,n):
    import rapid
    by=defaultdict(dict)
    for f in sorted(raw.glob('*/done')):
        for w,t,j,x,y,h in rapid.filehits(f.parent/'hits'):
            by[t,j,x,y,h].setdefault(w,f.parent.name)
    out=[]
    for (t,j,x,y,h),words in sorted(by.items()):
        if len(words)<2:continue
        group=len(out)
        for word,source in sorted(words.items()):
            i=len(out)
            out.append(dict(id=i,group=group,time=t,phase=j,x=x,y=y,heading=h,run=source,rule=word))
    return out
def compare(data,prog):
    jobs=[]
    for k,g in itertools.groupby(data,key=lambda x:x['group']):
        for a,b in itertools.combinations(g,2):
            assert all(a[q]==b[q]for q in ('phase','time','x','y','heading'))
            jobs.append(' '.join(map(str,[a['id'],b['id'],a['time'],a['x'],a['y'],a['heading'],a['rule'],b['rule']]))+'\n')
    s=subprocess.check_output([prog],input=''.join(jobs),text=True)
    pairs=[];walks=[]
    for line in s.splitlines():
        k,*vals=line.split()
        keys='left right start x y rank length1 length2 shared reunion' if k=='walk' else 'left right same first swaps failed'
        (pairs if k=='pair'else walks).append(dict(zip(keys.split(),map(int,vals),strict=True)))
    assert len(pairs)==len(jobs)
    return pairs,walks
def summarize(n,data,pairs,walks):
    print(n,len(set(q['group'] for q in data)),len(data),len(pairs),len(walks),Counter((q['same'],q['failed']==-1,q['swaps'])for q in pairs).most_common(16))
    print(Counter((min(q['length1'],q['length2']),max(q['length1'],q['length2']))for q in walks).most_common(8))
if __name__=='__main__':
    n=sys.argv[1]
    dest=Path('work/site')
    data=groups(Path(sys.argv[2]),n)
    write(dest/f'groups{n}.csv',data)
    pairs,walks=compare(data,'work/twins')
    write(dest/f'pairs{n}.csv',pairs)
    if walks:write(dest/f'walks{n}.csv',walks)
    summarize(n,data,pairs,walks)
