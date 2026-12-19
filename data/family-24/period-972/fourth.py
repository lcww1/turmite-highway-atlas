import subprocess,random,concurrent.futures as cf
from pathlib import Path
from sys import argv
def attempt(i):
 r=random.Random(1500000+i)
 inp=''.join(prefix+format(r.getrandbits(200),'0200b').translate({48:76,49:82})+'\n' for _ in range(4096))
 p=subprocess.run(['work/pair15','targets15.txt',argv[3]],input=inp,text=True,check=True,capture_output=True)
 print(i,p.stderr.strip(),flush=True)
 if p.stdout:Path(f'work/fourth-{i}').write_text(p.stdout)
if __name__=='__main__':
 prefix=Path('work/p15').read_text().strip()
 with cf.ThreadPoolExecutor(10)as e:list(e.map(attempt,range(*map(int,argv[1:3]))))
