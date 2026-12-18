"""Diversify late reads of trajectories that reached a central split."""
from pathlib import Path
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import sys,random,csv,subprocess,time
from itertools import islice
import scan
W=Path('work')
def tails(fork,length,reps,seed):
    rand=random.Random(seed)
    order=list(csv.DictReader(open(fork)))
    for item in order:
        cycle=item['rule']
        lo=int(item['lo'])
        high=min(int(item['high']),length)
        if lo>=high:continue
        full=(cycle*((length+len(cycle)-1)//len(cycle)))[:length]
        for k in range(high-1,lo-1,-1):
            head=full[:k]+('L' if full[k]=='R' else 'R')
            bits=length-len(head)
            if bits<=reps:
                choices=range(1<<bits)
            else:
                choices=(rand.getrandbits(bits)for _ in range(1<<reps))
            for v in choices:
                w=head+(format(v,f"0{bits}b").translate({48:76,49:82})if bits else '')
                if w not in (w+w)[1:-1]:yield w
def launch(name,fork,length,reps,seed,limit,workers):
    import os
    os.environ["MASK"]=name+".mask"
    scan.dest=W/name;scan.dest.mkdir()
    scan.limit=str(limit);scan.app="work/focus";scan.targets="targets11.txt"
    jobs=scan.batches(tails(fork,length,reps,seed))
    with ThreadPoolExecutor(workers) as pool:
        while block:=list(islice(jobs,192)):
            for _ in pool.map(scan.test,block):pass
    from edges import rerun
    rerun(scan.dest,11,limit,2,'work/edge11','targets11.txt')
    (scan.dest/'done').write_text(f'fork {fork} {length} {reps} {seed} {limit}\n')
if __name__=='__main__':launch(*sys.argv[1:3],*map(int,sys.argv[3:]))
