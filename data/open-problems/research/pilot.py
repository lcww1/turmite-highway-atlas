"""Standalone first and last parts and conditional reduction. No production dispatch."""
from pathlib import Path
import shutil
from subprocess import run
import sys

if len(sys.argv) != 3:
    raise SystemExit('Usage: pilot.py LEAN_REPO PREPARED_WORK')
k,w=map(lambda x:Path(x).resolve(),sys.argv[1:3])
sys.path.insert(0,str(k/'studies/op02-campaign'))
import jobs
from plan import verify_pins,proposed,rows,HERE,relative,sha,must
from runtime import toolchain, lean_env
print(verify_pins(),toolchain())
root=Path('pilot').resolve()
root.mkdir()
must(shutil.disk_usage(root).free > 16*1024**3, 'insufficient space for scratch')
core,deps=jobs.prepared(w,54)
parents={str(relative(x['module'])):x['sha256'] for x in rows(HERE/'parents.csv')}
for rel,dig in deps.items():
    if parents.get(rel)!=dig: print('Fresh core differs from historical register:',rel,parents.get(rel),dig)
    (root/'objects'/rel).parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(core/rel,root/'objects'/rel)
    must(sha(root/'objects'/rel)==dig,rel)
grid=Path('.lake/finite-input/54/175.txt')
(root/grid).parent.mkdir(parents=True)
shutil.copyfile(w/'inputs'/grid,root/grid)
must(sha(root/grid)==sha(w/'inputs'/grid),'grid')
tasks=proposed(54)[1]
for idx in (175,198,0):
    print('Checking',tasks[idx][1],flush=True)
    jobs.build_one(root,tasks[idx])

scratch = root/'result'
scratch.mkdir()
shutil.copyfile(Path(__file__).resolve().with_name('Middle54.lean'),scratch/'Middle54.lean')
env=lean_env(root/'objects')
env['LEAN_PATH']=str(scratch)+':'+env['LEAN_PATH']
run(['lean','-j1','-s','196608','-o','Middle54.olean','Middle54.lean'],env=env,cwd=scratch,check=True)
run(['leanchecker','--verbose','Middle54'],env=env,cwd=scratch,check=True)
