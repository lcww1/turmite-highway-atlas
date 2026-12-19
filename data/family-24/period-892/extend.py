"""Try extensions of a transplanted free prefix. All positives need independent replay."""
import sys,random,subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from ledger import table
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here.parent/'period-732'),str(here.parent/'realisation')]
import targets,target
def trial(n):
    rows=table(root/'lengths.csv')
    order=sorted([q for q in table(root/'transfer.csv') if int(q['n'])==n],key=lambda z:int(z['time']))
    exe=dst/f'pair{n}'
    subprocess.run(['c++','-O3','-std=c++17','-DLANES=8','-DREF='+str(n),src/'paired.cpp','-o',exe],check=True)
    counts=dst/f'targets{n}.txt'
    counts.write_text(targets.table(n))
    def one(r):
        i=int(r['order'])
        rand=random.Random(1000*n+i)
        prefix=target.prefix(n)+rows[i]['prefix'][69:]
        def generate():
            for j in range(4096):
                tail=format(rand.getrandbits(116),'0116b').translate({48:76,49:82})
                yield prefix+tail
        p=subprocess.run([exe,counts,'110000'],text=True,input='\n'.join(generate())+'\n',capture_output=True,check=True)
        return ''.join(str(i)+' '+s+'\n'for s in p.stdout.splitlines()if s.startswith('hit '))
    with ThreadPoolExecutor(jobs)as pool:
        for s in pool.map(one,order):
            if s:print(s,end='',flush=True)
if __name__=='__main__':
    root,dst,src=map(lambda f:Path(f).resolve(),sys.argv[1:4]);jobs=int(sys.argv[4])
    for n in (13,14):trial(n)
