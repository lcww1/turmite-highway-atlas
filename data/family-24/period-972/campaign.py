import sys,time,subprocess,collections
from pathlib import Path
from edges import rerun
W=Path('work')
def hits(f):
 for path in [W/(f+'.log'),W/f/'checked.out']:
    if path.exists():
        for s in path.open():
            if s.startswith('hit ') and len(s.split())==7:
                _,w,t,j,x,y,h=s.split()
                yield w,*map(int,(t,j,x,y,h))
def run(name,start,bits,limit,workers,mode):
 f=W/name
 with (W/(name+'.log')).open('x')as log:
    if mode=='metal':
        f.mkdir()
        with (f/'marks.tsv').open('x')as marks,(f/'gpu.log').open('x')as stderr:
            subprocess.run(['work/filter',str(start),str(1<<bits),str(limit),'8192','184'],check=True,stdout=marks,stderr=stderr)
        subprocess.run([sys.executable,'-B','rescreen.py',f,str(limit),str(workers),'work/pair13','targets13.txt'],stdout=log,check=True)
    else:
        subprocess.run([sys.executable,'-B','sample.py','work/pair13','targets13.txt',f,str(limit),str(workers),'13','106','0','31',str(start),str(start+2**bits)],stdout=log,check=True)
 rerun(f,13,limit,workers,'work/edge13','targets13.txt')
 (f/'done').write_text(f'{mode} {start} {bits} {limit}\n')
 print(time.ctime(),name,len(list(hits(name))),len({min(j,1079-j)for w,t,j,x,y,h in hits(name)}),flush=True)
if __name__=='__main__':
    mode,workers,offset,bits,limit,count=sys.argv[1:]
    for k in range(int(count)):
        start=(int(offset)<<20)+(k<<int(bits))
        if k and (W/'enough').exists():break
        run(mode+str(start>>20),start,int(bits),int(limit),int(workers),mode)
