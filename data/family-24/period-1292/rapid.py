"""Recreate one GPU sample and replay the distinct reported prefixes on the CPU."""
from pathlib import Path
from collections import Counter
import csv,hashlib,sys,subprocess
W=Path('work')
def filehits(f):
    for line in f.open():
        if line.startswith('hit '):
            _,w,*nums=line.split()
            yield (w,*map(int,nums))
def hits(name):
    p=W/name
    if (p/'mini').exists():yield from filehits(p/'mini');return
    if (p/'hits').stat().st_size<1000000:yield from filehits(p/'hits');return
    a={}
    for w,t,j,x,y,h in filehits(p/'hits'):
        d=a.setdefault(fold(j),{})
        if len(d)<355:d.setdefault((t,j,x,y,h),w)
    with (p/'mini').open('w')as f:
        for d in a.values():
            for k,v in d.items():print('hit',v,*k,file=f)
    yield from filehits(p/'mini')
def complete():return sorted(p.parent.name for p in W.glob('*/done'))
def fold(j):return min(j,2911-j)
def col(i):return min(i%16,15-i%16)
def covered(names=None):
    return {fold(r[2]) for n in (complete() if names is None else names) for r in hits(n)}
def status():
    r=covered()
    print(len(r),[sum(col(i)==k for i in r)for k in range(8)],sorted(set(range(1456))-r)if len(r)>1400 else '',flush=True)
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def sample(name,limit,seed,reps,inp,blocks=14):
    root=W/name;root.mkdir()
    heads=inp/(name+'.heads');mask=inp/(name+'.mask')
    a=len(heads.read_text().split())
    print(name,a*reps,limit,flush=True)
    with (root/'marks').open('w')as f,(root/'stderr').open('w')as g:
        subprocess.run([W/'g17',str(limit),str(seed),str(reps),heads,mask,str(blocks)],stdout=f,stderr=g,check=True)
    # Identical spelled prefixes yield identical blank histories.
    seq=sorted(set((root/'marks').read_text().splitlines()))
    with (root/'hits').open('w')as f,(root/'cpu').open('w')as g:
        subprocess.run([W/'pair17','targets17.txt',str(limit)],input=''.join(s+'\n'for s in seq),text=True,stdout=f,stderr=g,check=True)
    n,k,b,*_=map(float,(root/'cpu').read_text().split())
    assert n==len(seq) and b==0
    total=len(covered([name]))
    args=[name,limit,seed,reps,blocks,a*reps,len(seq),int(k),total,digest(root/'hits')]
    (root/'done').write_text(','.join(map(str,args))+'\n')
    print(name,len(seq),int(k),total,flush=True)
    return args
def launch(name,limit,seed,reps,heads,mask):
    Path(name+'.heads').write_text(''.join(s+'\n'for s in sorted(set(heads))))
    Path(name+'.mask').write_text(''.join(str(j)+'\n'for j in sorted(set(mask))))
    sample(name,limit,seed,reps,Path('.'))
    status()
if __name__=='__main__':status()
