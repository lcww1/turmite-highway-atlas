"""Summarise raw runs and identify equal short histories by the entire read prefix."""
from pathlib import Path
import hashlib,sys,csv
from collections import Counter
def table(f):
    with f.open() as z:return list(csv.DictReader(z))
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
    value=int(s[63:].translate(str.maketrans('LR','01')),2)
    return (value-0x243F6A8885A308D3)*pow(0x9E3779B97F4A7C15,-1,1<<31)%(1<<31)
names=['cpu0']+['metal'+str(i)for i in range(0,120,8)]+['first','second','central','more','third','lift','deep','near','delta','rim','six','exterior']
labels=[z+k for z in 'FG'for k in ('','pre','east','south','sr','nr')]+['V_north','J_east','J_west','J_EL','J_WR','K_west','U_north']
def build(raw,src,dest):
    selected=table(src/'sources.csv')
    fixed=table(src/'fixed11.csv')
    events={(q['run'],q['source_word'],r['time'],str(80*int(r['a'])+10*int(r['b'])+int(r['c'])),r['x'],r['y'],r['heading']) for q,r in zip(selected,fixed,strict=True)}
    assert len(events)==280
    chosen=set();covered=set();seen=set()
    screen=[];sign=Counter();example={}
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
        gpu=f/'marks.tsv'
        pop=2**int(p[1])if m=='metal'else n
        digest=hashlib.sha256()
        orders=set();total=0
        for s in data(raw,name):
            _,w,t,j,x,y,h=s.split()
            total+=1;digest.update(s.encode())
            ev=name,w,t,j,x,y,h
            if ev in events:chosen.add(ev)
            orders.add(min(int(j),559-int(j)))
        assert positives==total and borders==0
        old=len(seen)
        if name=='cpu0':
            all_cpu=set(data(raw,name))
            assert len(all_cpu)==21 and all_cpu=={s for s in data(raw,'metal0')if index(s.split()[1])<2**21}
        else:
            covered.update(orders)
            for s in (raw/(name+'.survey')).open():
                nref,w,t,j,x,y,h,b,*z=s.split()
                assert len(z)==21 and nref=='11'
                key=t,j,x,y,h,cycle(w,int(b))
                if key in seen:continue
                seen.add(key)
                q=tuple(map(int,z[:12]+z[14:]))
                assert q[7]==q[9]+q[12] and q[2]==q[13]+q[14]
                assert q[12]==q[15]+q[16]
                sign[q]+=1
                example.setdefault(q,dict(run=name,rule=w,time=t,index=j,x=x,y=y,heading=h,peak=b))
        screen.append(dict(run=name,parameters=line,mask=int(name in names[names.index('third'):]),trials=pop,
          cpu=n,borders=borders,retained=total,orders=len(orders),cumulative=len(covered),new_records=len(seen)-old,
          batches_sha256=batches.hexdigest(),results_sha256=digest.hexdigest(),
          marks_sha256=hashlib.sha256(gpu.read_bytes()).hexdigest()if gpu.exists()else ''))
    assert len(covered)==280 and chosen==events
    profiles=[dict(zip(labels,q,strict=True),records=sign[q],**example[q])for q in sorted(sign)]
    write(dest/'runs.csv',screen);write(dest/'supply.csv',profiles)
    print(sum(q['trials']for q in screen[1:]),'trials',sum(q['retained']for q in screen[1:]),'retained hits',len(seen),'distinct records',len(sign),'profiles')
if __name__=='__main__':build(*map(Path,sys.argv[1:]))
