"""Screen fixed words for any length-six split, either block first."""
from pathlib import Path
from itertools import product
import sys,subprocess,concurrent.futures as cf
def words(last):
    forced=('LLLLRL'*6)[:33]
    for n in range(7,last+1):
        w=forced[:n]
        if (w*6)[:33]!=forced:continue
        for xs in product("LR",repeat=max(0,n-33)):
            s=w+''.join(xs)
            if s not in (s+s)[1:-1]:yield s
def first(d):
    a,b,c=d
    return ''.join('R'+'L'*i for i in [0,0,1,2,8,4,12,12,2,4*(a+2),4*a+2,2,8,4*(b+1),4*b,
        12,1,8,2,1,16,4*c,4*c,1,14,12,0,1,16])
def flip(d):
    return tuple(x-y for x,y in zip((1,2,4),d))
splits=list(product(range(2),range(3),range(5)))
def cycles():
    return [first(d)+first(flip(d)) for d in splits]
def search(job):
    i,b=job
    f=dst/f'{i}.txt'
    q=subprocess.run([binary,limit],text=True,input=targets+'\n'.join(b)+'\n',capture_output=True)
    if q.returncode:raise RuntimeError((i,q.stderr))
    assert len(q.stdout.splitlines())==len(b)
    f.write_text(q.stdout)
    print(i,*(s for s in q.stdout.splitlines() if int(s.split(',')[3])),flush=True)
if __name__=='__main__':
    binary,path,limit,last,workers=sys.argv[1:]
    targets='\n'.join(cycles())+'\n'
    dst=Path(path)
    dst.mkdir()
    a=list(words(int(last)))
    print(len(a),len(set(s[:40] for s in cycles())),flush=True)
    with cf.ThreadPoolExecutor(int(workers)) as pool:
        list(pool.map(search,enumerate([a[j:j+256] for j in range(0,len(a),256)])))
