"""Provenance of sampled discovery runs. The certificates are independent of these samples."""
from pathlib import Path
import hashlib,sys,csv
from collections import Counter
def table(f):
    with f.open()as z:return list(csv.DictReader(z))
def write(f,rows):
    with f.open("w")as g:
        c=csv.DictWriter(g,list(rows[0]),lineterminator="\n");c.writeheader();c.writerows(rows)
def data(raw,n):
    for f in (raw/(n+'.log'),raw/n/'checked.out'):
        if f.exists():
            for line in f.open():
                if line.startswith('hit '):yield line
def cycle(w,p):return (w*((p+len(w)-1)//len(w)))[:p]
def index(s):
    value=int(s[75:].translate(str.maketrans('LR','01')),2)
    return (value-0x243F6A8885A308D3)*pow(0x9E3779B97F4A7C15,-1,1<<31)%(1<<31)
def build(raw,src,names):
    selected=table(src/'sources.csv')
    fixed=table(src/'fixed13.csv')
    events={(q['run'],q['source_word'],r['time'],str(120*int(r['a'])+12*int(r['b'])+int(r['c'])),r['x'],r['y'],r['heading']) for q,r in zip(selected,fixed,strict=True)}
    assert len(events)==540
    chosen=set();covered=set();screen=[]
    for name in names:
        f=raw/name
        line=(f/'done').read_text().strip()
        m,*p=line.split()
        batches=hashlib.sha256()
        n=positives=borders=0
        for k,file in enumerate(sorted(f.glob('*.sum'),key=lambda q:int(q.stem))):
            i,h,a,b,c,_=file.read_text().split()
            assert int(i)==k
            batches.update((' '.join((i,h,a,b,c))+'\n').encode())
            n+=int(a);positives+=int(b);borders+=int(c)
        pop=2**int(p[1]) if m=='metal' else n
        if m=='sprout':pop=len((src/'inputs'/(name+'.heads')).read_text().splitlines())*int(p[2])
        digest=hashlib.sha256()
        orders=set();total=0
        for s in data(raw,name):
            _,w,t,j,x,y,h=s.split()
            total+=1;digest.update(s.encode())
            ev=name,w,t,j,x,y,h
            if ev in events:chosen.add(ev)
            orders.add(min(int(j),1079-int(j)))
        assert positives==total and borders==0,(name,positives,total,borders)
        if name=='cpu0':
            all_cpu=set(data(raw,name))
            assert all_cpu=={s for s in data(raw,'metal0')if index(s.split()[1])<2**20}
        else:covered.update(orders)
        screen.append(dict(run=name,parameters=line,trials=pop,cpu=n,borders=borders,retained=total,orders=len(orders),cumulative=len(covered),batches_sha256=batches.hexdigest(),results_sha256=digest.hexdigest()))
    assert len(covered)==540 and chosen==events,events-chosen
    print(sum(q['trials']for q in screen[1:]),'sampled trials',sum(q['retained']for q in screen[1:]),'positive records')
    return screen
if __name__=='__main__':
    raw,src=map(Path,sys.argv[1:3])
    names=(src/'batches.txt').read_text().split()
    out=build(raw,src,names)
    write(src/'runs.csv',out)
