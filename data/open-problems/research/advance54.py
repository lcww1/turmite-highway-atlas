"""Extend a completed standalone pilot with Part001 and check its join to Part000."""
from pathlib import Path
from subprocess import run
import shutil
import sys

if len(sys.argv) != 4:
    raise SystemExit('Usage: advance54.py LEAN_REPO PREPARED_WORK PILOT_DIRECTORY')
kit, prep, root = [Path(a).resolve() for a in sys.argv[1:]]
sys.path.insert(0, str(kit / 'studies/op02-campaign'))
import jobs
from plan import verify_pins, proposed, sha, must
from runtime import toolchain, lean_env

verify_pins()
toolchain()
_, deps = jobs.prepared(prep, 54)
for rel, digest in deps.items():
    must(sha(root/'objects'/rel) == digest, str(rel))
_, tasks, grids, _ = proposed(54)
for i in (0, 175, 198):
    jobs.validate(root, tasks[i])
grid = Path('.lake/finite-input/54/1.txt')
if not (root/grid).exists():
    shutil.copyfile(prep/'inputs'/grid, root/grid)
must(sha(root/grid) == grids[0]['sha256'], 'grid 1')
jobs.build_one(root, tasks[1])
scratch = Path('join54').resolve()
scratch.mkdir()
env = lean_env(root/'objects')
env['LEAN_PATH'] = str(scratch) + ':' + env['LEAN_PATH']
for module in ('Middle54', 'After001'):
    src = module + '.lean'
    shutil.copyfile(Path(__file__).resolve().with_name(src), scratch/src)
    run(['lean', '-j1', '-s', '196608', '-o', module+'.olean', src],
        cwd=scratch, env=env, check=True)
    run(['leanchecker', '--verbose', module], cwd=scratch, env=env, check=True)
