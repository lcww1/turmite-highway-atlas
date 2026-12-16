"""Enumerate primitive words passing the prefix theorem, up to reflection."""
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import subprocess, sys

LIMITS = {65:8122307,143:89462943,283:183138764}
HEADER = "n,length,limit,boundary,right,step,x,y,heading,markers,matches,best,first,clock,a,b,c,period,dx,dy,rights,checks"


def candidates(n,extra=4):
    ref = "L"*(n-2)+"RL"
    forced = (ref*6)[:6*n-3]
    for length in range(1,len(forced)+extra+1):
        word = forced[:length]
        if length<len(forced) and forced[length:]!=forced[:-length]:
            continue
        for suffix in product("LR",repeat=max(0,length-len(forced))):
            s = word+"".join(suffix)
            if s not in (s+s)[1:-1]:
                yield s


def tasks():
    for n in LIMITS:
        for i,word in enumerate(candidates(n,9 if n==143 else 4)):
            yield n,i,word


def collect(binary,folder,workers):
    folder.mkdir(exist_ok=True)
    def job(item):
        n,i,w = item
        file = folder/f"{n}-{i}.txt"
        if file.exists():
            assert len(file.read_text().strip().split(","))==len(HEADER.split(","))
            return
        result = subprocess.check_output([binary],input=f"{n} {LIMITS[n]} {w}\n",text=True)
        file.write_text(result)
        print(n,i,result.strip(),flush=True)
    with ThreadPoolExecutor(workers) as pool:
        list(pool.map(job,tasks()))


if __name__=="__main__":
    collect(sys.argv[1],Path(sys.argv[2]),int(sys.argv[3]))
