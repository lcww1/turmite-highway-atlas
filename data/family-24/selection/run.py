from pathlib import Path
import csv,sys,subprocess,time,concurrent.futures as cf
def run(row):
    n,k=row
    f=directory/f'{n}.txt'
    t=time.monotonic()
    p=subprocess.run([str(program),str(n),str(k)],stdout=subprocess.PIPE,check=True)
    f.write_bytes(p.stdout)
    print(n,round(time.monotonic()-t,2),flush=True)
if __name__=='__main__':
    directory=Path(sys.argv[1])
    program=Path(sys.argv[2]).resolve()
    with open(sys.argv[3]) as f: rows=[(int(r['n']),int(r['completed_rights'])) for r in csv.DictReader(f)]
    assert [n for n,_ in rows]==list(range(7,690))
    directory.mkdir(exist_ok=True)
    special={5:1761316214,6:178740544,65:8122307,143:89462943,283:183138764}
    jobs=list(special.items())+sorted(((n,k) for n,k in rows if n not in special),key=lambda t:-t[1])
    with cf.ThreadPoolExecutor(max_workers=int(sys.argv[4])) as pool:
        list(pool.map(run,jobs))
