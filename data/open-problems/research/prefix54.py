"""Join a consecutive length-54 prefix using the pinned standalone kit."""
from pathlib import Path
from subprocess import run
import shutil
import sys


def source(last):
    if not 2 <= last < 174:
        raise ValueError('choose a last part between 2 and 173')
    step = 983040
    imports = ''.join(f'import TurmiteLean.Highways.SingleRight.Finite54.Part{i:03d}\n'
                      for i in range(1, last + 1))
    return f'''import Middle54
{imports}
set_option maxHeartbeats 0
set_option maxRecDepth 200000

#quick_group checkedPrefix54 srNamed54p 1 {last}

namespace TurmiteLean.Highways.SingleRight.Blank.Pilot54
open KernelMachine Checked54 Compression

theorem through{last:03d} :
    iterate 52 {(last+1)*step} (start 885) = srNamed54p{last}._end :=
  @Quick.blank 52 {(last+1)*step} 885 srNamed54p{last}._end
    (@Quick.join 52 983040 {last*step} srNamed54p0._entry srNamed54p0._end
      srNamed54p{last}._end srNamed54p0 checkedPrefix54)

def Tail{last:03d} : Prop :=
  Quick.Block 52 {(174-last)*step} srNamed54p{last}._end srNamed54p175._entry

theorem middleAfter{last:03d} (rest : Tail{last:03d}) : Middle :=
  @Quick.join 52 {last*step} {(174-last)*step} srNamed54p0._end srNamed54p{last}._end
    srNamed54p175._entry checkedPrefix54 rest

theorem leastAfter{last:03d} (rest : Tail{last:03d}) :
    Highway (fun i => orbit (word 52) (9352001986+i)) 2972 (-2,2) :=
  leastOfMiddle (middleAfter{last:03d} rest)

#print axioms through{last:03d}
#print axioms middleAfter{last:03d}
#print axioms leastAfter{last:03d}
end TurmiteLean.Highways.SingleRight.Blank.Pilot54
'''


def main():
    if len(sys.argv) != 5:
        raise SystemExit('Usage: prefix54.py LEAN_REPO PREPARED_WORK PILOT_DIRECTORY LAST')
    kit, prep, root = [Path(a).resolve() for a in sys.argv[1:4]]
    last = int(sys.argv[4])
    src = source(last)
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
    for i in range(1, last + 1):
        grid = Path(f'.lake/finite-input/54/{i}.txt')
        if not (root/grid).exists():
            shutil.copyfile(prep/'inputs'/grid, root/grid)
        must(sha(root/grid) == grids[i-1]['sha256'], str(grid))
        jobs.build_one(root, tasks[i])
        data = jobs.validate(root, tasks[i])
        print(data['module'], data['source_sha256'], data['sha256'], flush=True)
    scratch = Path(f'join54-{last:03d}').resolve()
    scratch.mkdir()
    env = lean_env(root/'objects')
    env['LEAN_PATH'] = str(scratch) + ':' + env['LEAN_PATH']
    shutil.copyfile(Path(__file__).resolve().with_name('Middle54.lean'), scratch/'Middle54.lean')
    (scratch/'Prefix54.lean').write_text(src)
    for module in ('Middle54', 'Prefix54'):
        run(['lean', '-j1', '-s', '196608', '-o', module+'.olean', module+'.lean'],
            cwd=scratch, env=env, check=True)
        run(['leanchecker', '--verbose', module], cwd=scratch, env=env, check=True)


if __name__ == '__main__':
    main()
