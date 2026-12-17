"""Rebuild the five complete chains in a clean pinned Lean checkout."""
from pathlib import Path
import csv,hashlib,os,shutil,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor

STRIDE = 524288
CHUNK = 16384
OFF = {389:176,860:192,861:624,863:608,1644:736}

def rows(src,name):
    with (Path(src)/name).open() as f:
        return list(csv.DictReader(f))

def data(src):
    tests=rows(src,'survey.csv')
    for info in rows(src,'rules.csv'):
        w=info['rule']
        m=len(w)
        count=int(next(r['first'] for r in tests if (r['n'],r['index'])==(info['n'],info['index'])))+174
        assert int(info['length'])==m and w.count('R')
        yield m,count,w,info

def table(w):
    return sum((w+w).index('R',j)-j << (12*j) for j in range(len(w)))

def stem(m,i):
    return f'Parts/C{m}P{i}'

def header(m,k,w,i):
    src=f'proposals/{m}/{i}.txt' if i else ''
    length=min(STRIDE,k-STRIDE*i)
    return f'''import TurmiteLean.CarrierParts
set_option maxRecDepth 200000
set_option maxHeartbeats 0
#carrier_part p{m}part{i} {m} 0x{table(w):x} {OFF[m]} "{src}" {CHUNK} {length}
'''

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def env():
    return dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()+os.pathsep+os.getcwd())

def run(job):
    m,k,w,i=job
    base=stem(m,i)
    src,obj,ok,log=(Path(base+suffix) for suffix in ['.lean','.olean','.ok','.log'])
    if ok.exists():
        assert src.read_text()==header(m,k,w,i) and digest(obj)==ok.read_text().strip()
        return
    if shutil.disk_usage('.').free<30*2**30: raise RuntimeError("low disk space")
    src.write_text(header(m,k,w,i))
    t=time.monotonic()
    with log.open('w') as f:
        subprocess.run([lean,'-s','131072',str(src),'-o',str(obj)],stdout=f,stderr=subprocess.STDOUT,env=environ,check=True)
    ok.write_text(digest(obj)+'\n')
    print(time.strftime('%Y-%m-%dT%H:%M:%S'),m,i,round(time.monotonic()-t,2),obj.stat().st_size,flush=True)

def generate(job):
    m,k,w,info=job
    folder=Path('proposals')/str(m)
    folder.mkdir(parents=True,exist_ok=True)
    v=subprocess.check_output(['./emit',folder,w,str(OFF[m]),'1800',str(k),str(STRIDE)],text=True)
    assert int(v.split()[0])==int(info['certified_from'])
    (folder/'head.txt').write_text(v)
    print('grid',m,v.strip(),flush=True)

if __name__=='__main__':
    Path('Parts').mkdir(exist_ok=True)
    environ=env()
    lean=subprocess.check_output(['lake','env','which','lean'],text=True).strip()
    group=[r for r in data(sys.argv[1]) if not sys.argv[3:] or str(r[0]) in sys.argv[3:]]
    assert group and __debug__
    with ThreadPoolExecutor(int(sys.argv[2])) as pool:
        list(pool.map(generate,group))
        jobs=[(m,k,w,i) for m,k,w,_ in group for i in range((k+STRIDE-1)//STRIDE)]
        for task in pool.map(run,jobs):
            pass
    print("complete",len(jobs),flush=True)
