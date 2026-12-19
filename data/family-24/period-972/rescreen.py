"""Recheck every marked 106-letter word from blank on the CPU."""
import sys,collections
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import sample,scan
def word(i):
    return next(sample.words(13,106,0,31,i,i+1))
def hits(folder):
    return {x for p in folder.glob('*.txt') for x in p.read_text().splitlines() if x.startswith('hit ')}
def replay(folder,limit,workers,cpu,table):
    mask=collections.Counter()
    def words():
        prev=-1
        for line in (folder/'marks.tsv').open():
            row,code=map(int,line.split())
            assert prev<row and code in (1,2,3)
            mask[code]+=1
            prev=row
            yield word(row)
    scan.app=str(cpu);scan.limit=str(limit);scan.targets=str(table);scan.dest=folder
    with ThreadPoolExecutor(workers)as pool:
        for _ in pool.map(scan.test,scan.batches(words())):pass
    print("CPU replay",dict(mask),len(hits(folder)),flush=True)
if __name__=='__main__':
    replay(Path(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],sys.argv[5])
