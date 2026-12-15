"""Gather the remaining positive records in the pinned coverage register."""
import csv,io,sys,zipfile,math
from pathlib import Path
from collections import defaultdict,Counter
from prepare import read,write
from expand_prepare import plan

def extend(root,work,out):
    base=root/'data'
    runs,candidates=plan(root)
    extra=out/'wider'
    extra.mkdir(exist_ok=True)
    charts={r['rule']:r for r in read(base/'highways.csv')}
    pre={r['word']for r in read(out/'minima.csv')}
    vectors={}
    sheets={s:zipfile.ZipFile(base/s/'evidence.zip')for s in ('thirteen','fourteen')}
    labels={}
    for r in (work/'tacks.labels').read_text().splitlines():
        w,t,seq=r.split()
        labels[w]=bytes(ord(c)-97 for c in seq)
    assert len(labels)==len(candidates)
    sources=[]
    seen=Counter()
    X=[0,1,0,-1];Y=[1,0,-1,0]
    with (work/'wider.meta').open('w')as meta,(work/'wider.in').open('w')as identifiers,(work/'wider.bin').open('wb')as stream:
        for w,r in runs.items():
            if w in pre:continue
            p,dx,dy=map(int,[r['period'],r['dx'],r['dy']])
            ref=r['replay_ref'].split('/')[0]
            kind=''
            if r['status']=='repetition':
                basis=r['proof_basis']
                raw=bytes(v%len(w)for v in vectors[basis])
                kind='repeated'
                ref=basis
            elif w in labels:
                raw=labels[w]
                clock,source=candidates[w]
                kind='replay'
                if source:
                    cycle=''.join(w[u]for u in raw)
                    previous=source['turns']
                    if w!=source['word']:previous=previous.translate(str.maketrans('LR','RL'))
                    assert len(cycle)==len(previous)==p and cycle in previous*2,w
                ref=str(clock+3*p)
            else:
                if w in charts:
                    master=charts[w]['trace_rule']
                    if master not in pre:
                        src=read(base/'traces'/(master+'.csv'))
                        ref=master
                        kind='archive'
                if not kind:
                    kind='follow-up'
                    if ref in sheets:
                        src=list(csv.DictReader(io.StringIO(sheets[ref].read(w+'/trace.csv').decode())))
                    elif ref=='sweep':src=read(base/ref/(w+'.csv'))
                    else:src=read(base/ref/w/'trace.csv')
                raw=bytes(int(z['read'])for z in src)
            assert len(raw)==p and max(raw)<len(w),w
            # Reconstruct the entire infinite-site histories directly from events.
            # Record displacements in the frame where the first heading is north.
            x=y=h=0;events=[];moves=[]
            for label in raw:
                events.append((x,y))
                h=(h+(1 if w[label]=='R'else -1))%4
                x+=X[h];y+=Y[h]
                moves.append(h)
            assert h==0 and (x,y)in ((dx,dy),(-dx,-dy),(dy,-dx),(-dy,dx)),(w,x,y,dx,dy)
            assert x or y
            assert bytes(moves) not in (bytes(moves)*2)[1:-1],w
            g=math.gcd(abs(x),abs(y));u=x//g;v=y//g
            lines=defaultdict(list)
            for i,(a,b)in enumerate(events):
                # z + D increments the linear projection by exactly x^2+y^2.
                q,res=divmod(x*a+y*b,x*x+y*y)
                lines[u*b-v*a,res].append((i-q*p,i))
            ranks=[-1]*p
            for pts in lines.values():
                for k,(_,i)in enumerate(sorted(pts)):
                    ranks[i]=k
                    assert k%len(w)==raw[i],(w,i,k,raw[i])
            vectors[w]=ranks
            print(w,p,x,y,0,0,0,-1,file=meta)
            print(w,p,file=identifiers)
            stream.write(raw)
            sources.append(dict(word=w,status=r['status'],source=kind,reference=ref,period=p,dx=x,dy=y,site_orbits=len(lines),peak_visits=1+max(ranks)))
            seen[kind]+=1
    assert len(sources)+len(pre)==len(runs)==8475
    print('Extension',seen, 'period moves',sum(r['period']for r in sources))
    write(extra/'input.csv',sources)
if __name__=='__main__':
    assert __debug__
    extend(*map(Path,sys.argv[1:]))
