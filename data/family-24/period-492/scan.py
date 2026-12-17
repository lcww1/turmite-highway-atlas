"""Reproducible blank searches over extensions of the forced prefix, parameterised by the reference length."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import sys,subprocess,hashlib,time
from itertools import islice
def opening(n):return (('L'*(n-2)+'RL')*6)[:6*n-3]
def spells(ref,start,stop):
    prefix=opening(ref)
    for n in range(start,stop+1):
        for j in range(1<<(n-len(prefix))):
            w=prefix+format(j,'0%db'%(n-len(prefix))).translate({48:76,49:82})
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
    receipt=dest/f'{i}.sum'
    if receipt.exists():
        assert receipt.read_text().split()[1]==hashlib.sha256(data).hexdigest()
        return
    p=subprocess.run([app,targets,limit],input=data,capture_output=True)
    if p.returncode:raise RuntimeError((i,p.stderr))
    stats=p.stderr.decode().split()
    assert int(stats[0])==len(block)
    events=p.stdout.decode()
    if events:
        (dest/f'{i}.txt').write_text(events)
    (dest/f'{i}.sum').write_text(f'{i} {hashlib.sha256(data).hexdigest()} '+p.stderr.decode())
    if i%100==0:print(time.ctime(),i,*stats,flush=True)
    for e in events.splitlines():
        if e.startswith('hit '):print(e,flush=True)

if __name__=='__main__':
    app,targets,out,limit,workers,ref,first,last=sys.argv[1:]
    dest=Path(out)
    dest.mkdir(exist_ok=True)
    t=time.monotonic()
    with ThreadPoolExecutor(int(workers)) as pool:
        groups=batches(spells(int(ref),int(first),int(last)))
        while block:=list(islice(groups,256)):
            for _ in pool.map(test,block):pass
    print('done',time.monotonic()-t)
