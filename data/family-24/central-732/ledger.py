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
def build(raw,src,dest):
    counts=Counter()
    seen=set()
    screen=[]
    examples={}
    wanted=table(src/'witnesses.csv')
    keys={tuple(r[k]for k in ('time','x','y','heading')):r for r in wanted}
    origins={}
    for name in ['control644','deep644','deep660','deep676','deep692','deep708','same','long','mid','centre','last']:
        f=raw/name
        d=hashlib.sha256()
        tests=positive=edge=0
        for q in sorted(f.glob('*.sum'),key=lambda p:int(p.stem)):
            i,h,a,b,c,_=q.read_text().split()
            d.update((' '.join([i,h,a,b,c])+'\n').encode())
            tests+=int(a);positive+=int(b);edge+=int(c)
        marks=f/'marks.tsv'
        pop=2**24 if marks.exists() else tests
        nr=0;sig=hashlib.sha256();late=0
        for s in data(raw,name):
            nr+=1;sig.update(s.encode())
            _,w,t,j,x,y,h=s.split()
            late+=int(t)>=44000
            r=keys.get((t,x,y,h))
            if r and cycle(w,int(r['peak']))==cycle(r['rule'],int(r['peak'])):
                origins.setdefault(r['order'],dict(order=r['order'],run=name,source_word=w,peak=r['peak'],rule=r['rule']))
        assert positive<=nr<=positive+edge
        if name=='control644':
            first=set(data(raw,name))
            def index(s):
                word=s.split()[1]
                value=int(word[57:].translate(str.maketrans("LR","01")),2)
                return (value-0x243F6A8885A308D3)*pow(0x9E3779B97F4A7C15,-1,1<<31)%(1<<31)
            assert first=={s for s in data(raw,'deep644')if index(s)<675282944+2**22} and len(first)==48
        else:
            for line in (raw/(name+'.survey')).open():
                n,w,t,j,x,y,h,p,*fields=line.split()
                key=(t,j,x,y,h,cycle(w,int(p)))
                if key in seen:continue
                seen.add(key)
                q=tuple(map(int,fields))
                counts[q]+=1
                examples.setdefault(q,dict(run=name,rule=w,time=t,index=j,x=x,y=y,heading=h,rank_count=p))
        screen.append(dict(run=name,parameters=(f/'done').read_text().strip(),tested=pop,CPU_inputs=tests,edge=edge,positive=nr,at_least_44000=late,
            batches_sha256=d.hexdigest(),marks_sha256=hashlib.sha256(marks.read_bytes()).hexdigest()if marks.exists()else '',positive_sha256=sig.hexdigest()))
    labels=[k+z for k in 'FG'for z in ('','pre','east','south','sr','nr')]
    profiles=[dict(zip(labels,q,strict=True),histories=counts[q],**examples[q])for q in sorted(counts)]
    assert len(origins)==len(wanted)
    write(dest/'search.csv',screen);write(dest/'profiles.csv',profiles)
    write(dest/'sources.csv',sorted(origins.values(),key=lambda r:int(r['order'])))
    print('qualifying runs',sum(q['tested']for q in screen[1:]),sum(q['positive']for q in screen[1:]),'late',sum(q['at_least_44000']for q in screen[1:]),'prefixes',len(seen),counts)
if __name__=='__main__':build(*map(Path,sys.argv[1:]))
