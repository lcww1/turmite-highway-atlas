from pathlib import Path
import csv,subprocess,concurrent.futures as cf,sys
def words(max_length):
    base='LLLRL'
    pre=(base*6)[:27]
    for n in range(6,max_length+1):
        if n<=len(pre):
            if not (pre[:n]*6).startswith(pre): continue
        for i in range(2**max(n-len(pre),0)):
            w=pre[:n]+''.join('R' if i>>k&1 else 'L' for k in range(n-len(pre)))
            if w not in (w+w)[1:-1]:yield w
def batch(job):
    i,b=job
    p=subprocess.run([binary,limit],input=targets+'\n'.join(b)+'\n',text=True,capture_output=True)
    if p.returncode:raise RuntimeError((i,p.stderr))
    assert len(b)==len(p.stdout.splitlines())
    (dst/str(i)).write_text(p.stdout)
    print(i,flush=True)
if __name__=='__main__':
    binary,sl,dest,limit,n,workers=sys.argv[1:]
    targets=''.join(r['turns']+'\n' for r in csv.DictReader(open(sl)))
    dst=Path(dest)
    dst.mkdir(exist_ok=True)
    tasks=list(words(int(n)))
    print(len(tasks),flush=True)
    with cf.ThreadPoolExecutor(max_workers=int(workers)) as pool:
        list(pool.map(batch,enumerate([tasks[i:i+256] for i in range(0,len(tasks),256)])))
