"""Reproducible blank searches over extensions of the forced 33-letter prefix."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import sys,subprocess,hashlib,time,random
from itertools import islice
prefix=('LLLLRL'*6)[:33]
def spells(start,stop):
    for n in range(start,stop+1):
        for j in range(1<<(n-33)):
            w=prefix+format(j,'0%db'%(n-33)).translate({48:76,49:82})
            if w not in (w+w)[1:-1]:yield w

def batches(words):
    i=0
    while True:
        block=list(islice(words,1536))
        if not block:return
        yield i,block
        i+=1

def test(job):
    i,block=job
    data=('\n'.join(block)+'\n').encode()
    p=subprocess.run([app,targets,limit],input=data,capture_output=True)
    if p.returncode:raise RuntimeError((i,p.stderr))
    stats=p.stderr.decode().split()
    assert int(stats[0])==len(block)
    events=p.stdout.decode()
    if events:
        (dest/f'{i}.txt').write_text(events)
    (dest/f'{i}.sum').write_text(f'{i} {hashlib.sha256(data).hexdigest()} '+p.stderr.decode())
    if i%100==0 or events:print(time.ctime(),i,*stats,'\n'+events,flush=True)

if __name__=='__main__':
    app,targets,out,limit,workers,first,last=sys.argv[1:]
    dest=Path(out)
    dest.mkdir()
    t=time.monotonic()
    with ThreadPoolExecutor(int(workers)) as pool:
        for _ in pool.map(test,batches(spells(int(first),int(last)))):pass
    print('done',time.monotonic()-t)
