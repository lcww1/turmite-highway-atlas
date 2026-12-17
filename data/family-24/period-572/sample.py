"""Deterministic scans with a restricted or shuffled suffix after the forced reads."""
from pathlib import Path
import sys,time,scan
from concurrent.futures import ThreadPoolExecutor
from itertools import islice
def words(n,length,lower,upper,start,stop):
    forced=scan.opening(n)
    free=length-len(forced)
    assert 0<=start<stop<=1<<free and 0<=lower<=upper<=free
    mask=(1<<free)-1
    for j in range(start,stop):
        # An odd multiplier permutes all suffixes of a given width.
        k=(j*0x9E3779B97F4A7C15+0x243F6A8885A308D3)&mask
        if lower<=k.bit_count()<=upper:
            w=forced+format(k,f'0{free}b').translate({48:76,49:82})
            if w not in (w+w)[1:-1]:yield w
if __name__=='__main__':
    scan.app,scan.targets,dst,scan.limit,workers,*args=sys.argv[1:]
    scan.dest=Path(dst)
    scan.dest.mkdir()
    jobs=scan.batches(words(*map(int,args)))
    t=time.monotonic()
    with ThreadPoolExecutor(int(workers)) as pool:
        while block:=list(islice(jobs,256)):
            for _ in pool.map(scan.test,block):pass
    print("done",time.monotonic()-t)
