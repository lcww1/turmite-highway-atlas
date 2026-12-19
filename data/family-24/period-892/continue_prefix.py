"""Revisit the seven transplanted histories, now targeting the other reference.
Run after extend.py, using the same scratch directory for its CPU binaries."""
import sys,random,subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from ledger import table
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'realisation'))
import target
def attempt(job):
    i,k,seq,rep=job
    n=27-k
    prefix=target.prefix(n)+seq
    rng=random.Random((i*100+rep)*100+n)
    trials=''.join(prefix+format(rng.getrandbits(123),'0123b').translate({48:76,49:82})+'\n'for _ in range(4096))
    result=subprocess.run([W/f'pair{n}',W/f'targets{n}.txt','140000'],input=trials,text=True,capture_output=True,check=True)
    return ''.join(str(i)+' '+s+'\n'for s in result.stdout.splitlines()if s.startswith("hit "))

if __name__=='__main__':
    W=Path(sys.argv[1])
    seeds=table(here/'extend.csv')
    jobs=[]
    for j in range(6):
        for r in seeds:
            n=int(r['n'])
            jobs.append((int(r['parent']),n,r['rule'][6*n-3:int(r['peak'])],j))
    with ThreadPoolExecutor(int(sys.argv[2]))as pool:
        result=''.join(pool.map(attempt,jobs))
    for q in table(here/'chain.csv'):
        assert any(s.split()[0]==q['parent'] and s.split()[2].startswith(q['rule']) and
                   s.split()[3]==q['time'] for s in result.splitlines())
    print(result,end='')
