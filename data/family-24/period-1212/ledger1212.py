"""Validate optional discovery files separately from positive certificates."""
from pathlib import Path
import csv,hashlib,sys
from rapid import filehits,digest,fold
def table(f):
    with f.open()as z:return list(csv.DictReader(z))
def write(f,rows):
    with f.open('w')as g:
        c=csv.DictWriter(g,list(rows[0]),lineterminator='\n')
        c.writeheader();c.writerows(rows)
def cycle(w,p):return (w*((len(w)+p-1)//len(w)))[:p]
def prior(folder):
    lines=''
    for r in [r for name in ('more180','more181','fifth','variant')for r in table(folder/(name+'.csv'))]:
        a,b,c=(int(r[k])for k in 'abc')
        lines+=' '.join(['hit',r['rule'],r['time'],str(195*a+15*b+c),r['x'],r['y'],r['heading']])+'\n'
    return lines
def build(raw,site,plans):
    fixed=table(site/'fixed16.csv')
    selected=table(site/'sources.csv')
    required={(q['run'],q['source_word'],int(r['time']),195*int(r['a'])+15*int(r['b'])+int(r['c']),int(r['x']),int(r['y']),int(r['heading'])) for q,r in zip(selected,fixed,strict=True)}
    seen=set();covered=set();rows=[]
    for run,mode in plans:
        d=raw/run
        if run=='known':
            limit=seed=repeat=blocks=0;count=checked=retained=33;orders=5
            assert (d/'hits').read_text()==prior(site.parent/'period-1052')
            sha=digest(d/'hits')
        else:
            name,*stats,sha=(d/'done').read_text().strip().split(',')
            assert name==run
            limit,seed,repeat,blocks,count,checked,retained,orders=map(int,stats)
            assert sha==digest(d/'hits')
            assert count==repeat*len((site/'inputs'/(name+'.heads')).read_text().split())
            assert list(map(int,(d/'cpu').read_text().split()[:3]))==[checked,retained,0]
        local=set();total=0
        for event in filehits(d/'hits'):
            total+=1
            local.add(fold(event[2]))
            if (run,*event)in required:seen.add((run,*event))
        covered.update(local)
        assert len(local)==orders and total==retained
        rows.append(dict(run=run,mode=mode,limit=limit,seed=seed,repeat=repeat,blocks=blocks,trials=count,checked=checked,retained=retained,orders=orders,cumulative=len(covered),sha256=sha))
    assert len(required)==1170 and seen==required and covered==set(range(1170))
    print('Reported trials',sum(r['trials']for r in rows[1:]),'including possible overlaps')
    return rows
if __name__=='__main__':
    raw,site=map(Path,sys.argv[1:3])
    plans=[(r['run'],r['mode'])for r in table(site/'runs.csv')]
    assert build(raw,site,plans)==[dict(q,**{k:int(v)for k,v in q.items()if k not in ('run','mode','sha256')})for q in table(site/'runs.csv')]
