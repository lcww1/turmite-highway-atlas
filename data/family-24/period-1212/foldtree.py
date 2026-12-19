"""Revisit every unclassified GPU prefix on a larger scalar lattice.
Each batch controls an initial stretch of the lexicographic continuation tree.
The mass identity is checked for each batch and then each of 128 subtrees.
"""
import subprocess,itertools,sys,csv
from pathlib import Path
from collections import defaultdict,Counter
from finish17 import read,save,run,mass
def bits(n,k):
    return f'{n:0{k}b}'.translate({48:76,49:82})
def decode(file,d,p):
    deferred=[]
    index=0
    with file.open()as f:
        for line in f:
            tag,*v=line.split()
            if tag=='defer':
                w,t=v
                assert set(w)<=set('LR') and p<=len(w)<=d and int(t)<=600000
                deferred.append((w,int(t)))
            else:
                assert tag=='batch'
                j,a,b,last,m=map(int,v)
                assert j==index and a+b==1<<(d-p+13)
                assert mass([x for x,t in deferred],d)==b
                assert all(x.startswith(bits(j,p-13))for x,t in deferred)
                yield (j,a,b,last,m),sorted(deferred)
                deferred=[]
                index+=1
    assert not deferred and index==1<<(p-13)
def recover(file,wd,d,p,exe,table):
    base=(wd/'pA').read_text().strip()
    by=defaultdict(list)
    raw=[]
    batches=list(decode(file,d,p))
    deferred=defaultdict(list)
    for _,li in batches:
        for w,t in li:deferred[len(w)].append(w)
    replays={}
    for n,words in deferred.items():
        part=[]
        for line in run([exe,table,'600000',str(d-n)],[base+w for w in words]):
            part.append(line)
            if line.startswith('tree '):
                w=line.split()[1][len(base):]
                assert w not in replays
                replays[w]=part
                part=[]
        assert not part
    for data,li in batches:
        j,a,b,last,steps=data
        assert 18<=p<=20
        add=(bits(j,p-13) if p==20 else None)
        sub=defaultdict(list)
        for w,t in li:sub[len(w)].append(w)
        terminals=[];spent=0
        for n,words in sorted(sub.items()):
            for line in itertools.chain.from_iterable(replays.pop(w) for w in words):
                if line.startswith('tree '):
                    _,z,nodes,x,y,h,t,s=line.split()
                    assert z[len(base):] in words
                    spent+=int(s)
                    last=max(last,int(t))
                else:
                    assert line.split()[0]in ('pending','hit')
                    terminals.append(line)
        terminals.sort(key=lambda line:line.split()[1])
        raw.extend(terminals)
        if add is not None:
            f=[line.split()[1][len(base):]for line in terminals]
            a2=(1<<(d-7))-mass(f,d)
            assert a2>=a and all(x.startswith(add)for x in f)
            h=sum(r.startswith('hit ')for r in terminals)
            by[add]=[add,2*(a2+len(f))-1,a2,len(f)-h,h,last,steps+spent]
        if terminals and any(s.startswith('hit ')for s in terminals):
            print(j,'first',next(s.split()[1][len(base):]for s in terminals if s.startswith('hit ')),flush=True)
    assert not replays and len(set(raw))==len(raw)
    tag=f'tAd{d}'
    if p==20:
        assert len(by)==128
        save(wd/(tag+'.csv'),'added nodes exhausted deadline hits last steps',[by[key] for key in sorted(by)])
        (wd/(tag+'.txt')).write_text(''.join(s+'\n'for s in raw))
    return raw
if __name__=='__main__':
    d,p=map(int,sys.argv[1:3])
    w=Path('work')
    data=recover(w/f'F{d}.out',w,d,p,w/'tree17','targets17.txt')
    if len(sys.argv)>3:
        prior=Path(sys.argv[3]).read_text().splitlines()
        assert sorted(data)==sorted(prior),(len(data),len(prior),len(set(prior)-set(data)))
    print('Verified',d,len(data),Counter(z.split()[0]for z in data))
