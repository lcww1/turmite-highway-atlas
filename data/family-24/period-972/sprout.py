"""Optional sampled exploration of unwrapped continuations. No exclusions inferred."""
from pathlib import Path
import scan,sys,subprocess
from concurrent.futures import ThreadPoolExecutor
def replay(name,limit,seed,reps,workers,blocks=10):
    W=Path('work')
    dest=W/name;dest.mkdir()
    with (dest/'suggested').open('w')as g,(dest/'metal.log').open('w')as err:
        subprocess.run([W/'large',str(limit),str(seed),str(reps),name+'.heads',name+'.mask',str(blocks)],stdout=g,stderr=err,check=True)
    scan.app='work/pair13';scan.targets='targets13.txt';scan.limit=str(limit);scan.dest=dest
    with (dest/'suggested').open()as f,ThreadPoolExecutor(workers)as pool:
        for _ in pool.map(scan.test,scan.batches(z.strip() for z in f)):pass
    (dest/'done').write_text(f'sprout {limit} {seed} {reps}'+(f' {blocks}' if blocks!=10 else '')+'\n')
if __name__=='__main__':replay(sys.argv[1],*map(int,sys.argv[2:]))
