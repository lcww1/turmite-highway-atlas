"""Test all endings of a given width after a fixed extra prefix."""
from concurrent.futures import ThreadPoolExecutor
from itertools import islice
from pathlib import Path
import sys,time,scan
def variants(n,length,extra):
 prefix=scan.opening(n)+extra
 bits=length-len(prefix)
 assert bits>0 and set(extra)<=set("LR")
 for j in range(1<<bits):
    w=prefix+format(j,f'0{bits}b').translate({48:76,49:82})
    if w not in (w+w)[1:-1]:yield w
if __name__=='__main__':
    scan.app,scan.targets,dst,scan.limit,workers,n,length,extra=sys.argv[1:]
    scan.dest=Path(dst)
    scan.dest.mkdir()
    jobs=scan.batches(variants(int(n),int(length),extra))
    t=time.monotonic()
    with ThreadPoolExecutor(int(workers)) as pool:
        while block:=list(islice(jobs,128)):
            for _ in pool.map(scan.test,block):pass
    print("done",time.monotonic()-t)
