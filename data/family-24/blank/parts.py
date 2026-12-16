"""Check one exact chain of full grids. Run from the pinned Lean project."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse,hashlib,os,shutil,subprocess,time
TOTAL = 1761316214
STRIDE = 1048576
PARTS = (TOTAL+STRIDE-1)//STRIDE
def part(i):
    return 'Parts/Five%04d'%i
def header(i):
    path = 'proposals/%d.txt'%i if i else ''
    n = min(STRIDE,TOTAL-i*STRIDE)
    return f'''import TurmiteLean.FiveParts
set_option maxRecDepth 200000
set_option maxHeartbeats 0
#five_part fivePart{i} 3 1984 "{path}" 32768 {n}
'''
def digest(p):
    h=hashlib.sha256()
    with open(p,'rb') as f:
        for b in iter(lambda:f.read(1048576),b''):
            h.update(b)
    return h.hexdigest()
def env():
    return dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()+os.pathsep+os.getcwd())
def run(i):
    start=time.monotonic()
    name=part(i)
    src=Path(name+'.lean')
    obj=Path(name+'.olean')
    ok=Path(name+'.ok')
    if ok.exists():
        if src.read_text()!=header(i) or digest(obj)!=ok.read_text().strip():
            raise ValueError(name+' integrity error')
        return
    if shutil.disk_usage('.').free < args.reserve*2**30:
        raise RuntimeError("free space low")
    if i and not Path(f'proposals/{i}.txt').is_file():
        raise ValueError(f'missing proposal {i}')
    src.write_text(header(i))
    with open(name+'.log','w') as f:
        subprocess.run([lean,'-s','131072',str(src),'-o',str(obj)],stdout=f,stderr=subprocess.STDOUT,env=environ,check=True)
    ok.write_text(digest(obj)+'\n')
    print(time.strftime('%Y-%m-%dT%H:%M:%S'),i,round(time.monotonic()-start,2),obj.stat().st_size,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--workers',type=int,default=10)
    p.add_argument('--reserve',type=int,default=90,help='GiB of free space to preserve')
    p.add_argument('--first',type=int,default=0)
    p.add_argument('--stop',type=int,default=PARTS)
    args=p.parse_args()
    assert 0<=args.first<args.stop<=PARTS
    Path('Parts').mkdir(exist_ok=True)
    environ=env()
    lean=subprocess.check_output(['lake','env','which','lean'],text=True).strip()
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        for _ in pool.map(run,range(args.first,args.stop)):
            pass
    print('checked',args.first,args.stop,flush=True)
