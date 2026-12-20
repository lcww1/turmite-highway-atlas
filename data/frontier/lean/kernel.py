"""Run in the Lake environment. Log each invocation, module list, source hashes and exit."""
import subprocess,sys,hashlib,json,time,concurrent.futures
from pathlib import Path as P
here=P.cwd()
assert (here/'AllCases.lean').exists()
out=P(sys.argv[1]);out.mkdir()
names=sys.argv[2:]
assert len(names)==len(set(names)) and names
def chk(mods):
 cmd=['leanchecker']+mods
 start=time.monotonic()
 files={m:hashlib.sha256((here/(m.replace('.','/')+'.lean')).read_bytes()).hexdigest() for m in mods}
 p=subprocess.run(cmd,capture_output=True,text=True)
 data=dict(command=cmd,source_sha256=files,returncode=p.returncode,elapsed=time.monotonic()-start,stdout=p.stdout,stderr=p.stderr)
 (out/(mods[0]+'.json')).write_text(json.dumps(data,indent=2)+'\n')
 print(mods[0],len(mods),'status',p.returncode,'time',round(data['elapsed'],2),flush=True)
 if p.returncode:raise RuntimeError(str(data)[-1200:])
# Split the largest modules away from small jobs.
def size(m):return (here/(m.replace('.','/')+'.lean')).stat().st_size
jobs=[[] for _ in range(min(10,len(names)))]
for m in sorted(names,key=size,reverse=True):
 min(jobs,key=lambda g:sum(10000+size(x) for x in g)).append(m)
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
 list(pool.map(chk,jobs))
