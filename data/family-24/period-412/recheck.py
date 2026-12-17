from pathlib import Path
import sys,os,subprocess,time,hashlib
from choose412 import read
src=Path(sys.argv[1])
env=dict(os.environ,LEAN_NUM_THREADS=sys.argv[2],LEAN_PATH=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()+os.pathsep+os.getcwd())
checker=subprocess.check_output(['lake','env','which','leanchecker'],text=True).strip()
names=['Readout']+[f'Bound{n:02}'for n in range(15)]
names+=['Small'+r['length']+'x'+r['path']for r in read(src/'witnesses.csv')]
names+=['AllFifteen']
for i in range(0,len(names),12):
    group=names[i:i+12]
    for m in group:
        assert Path(m+'.olean').is_file() and "sorry" not in Path(m+'.log').read_text()
    p=subprocess.run([checker,'--verbose',*group],capture_output=True,text=True,env=env)
    if p.returncode:
        raise RuntimeError(p.stdout+'\n'+p.stderr)
    assert set(p.stdout.splitlines())=={"replaying "+name for name in group}
    print(p.stdout,end="",flush=True)
