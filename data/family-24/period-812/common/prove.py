"""Generate and check period-812 replacements in a scratch tree."""
import os
from pathlib import Path
import subprocess
import sys
from verify import HERE, rows, play, need

sys.path.insert(0, str(HERE.parent))
import proof812


def theorem(r, ref, prefix):
    m = int(r["length"])
    i = int(r["order"])
    if "rule" in r:
        w = r["rule"]
        ref = dict(ref, **r)
        need(ref['heading'] in ('1', '3'), 'horizontal entrance')
        delta = 2 if ref['heading'] == '1' else -2
        ref.update(dx=delta, dy=delta)
    else:
        w = prefix[:int(r["keep"])] + r["suffix"]
    t = int(r["time"])
    peak = play(w, t, ref)
    need(len(w) == m, i)
    old, src = proof812.script(dict(ref, rule=w, threshold=peak, time=t, certified_from=t))
    name = f"Short{m}x{i:03d}" + ("Alt" if (m, i, str(ref["a"])) == (178, 206, "2") else "")
    # Transfer the wrapped word without claiming this approach extends to every larger length.
    body = src.split("theorem every (")[0].replace(old, name)
    body += f"""theorem length : witness.turns.length = {m} := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end """ + name + "\n"
    return name, body


def records(short):
    prior = rows(HERE / "replacements.csv")
    if not short:
        return [r for r in prior if r['length'] == '182']
    chosen = [r for r in prior if r['length'] == '178']
    for r in rows(HERE / 'shorter.csv'):
        m, i = int(r['length']), int(r['order'])
        if m in (165, 166, 167, 168, 169, 170, 173) or i == 206 or (m in (171, 172) and i in (216, 226)):
            chosen.append(r)
    return chosen


def main():
    need(sys.argv[1:] in ([], ['--short']), 'usage: prove.py [--short]')
    short = bool(sys.argv[1:])
    need(Path("CheckPrefix.olean").exists(), "build CheckPrefix in a scratch tree first")
    ref = rows(HERE.parent / 'fixed11.csv')
    prefixes = rows(HERE.parent / 'lengths.csv')
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env["LEAN_PATH"] = os.getcwd() + os.pathsep + env.get("LEAN_PATH", "")
    reports = []
    selected = records(short)
    for r in selected:
        order = int(r['order'])
        name, src = theorem(r, ref[order], prefixes[order]['prefix'])
        print(name, flush=True)
        Path(name + ".lean").write_text(src)
        a = subprocess.run(["lean", "-j1", "-s", "196608", name + ".lean", "-o", name + ".olean"],
                           text=True, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(a.stdout, end="", flush=True)
        a.check_returncode()
        lines = a.stdout.splitlines()
        need(len(lines) == 5, lines)
        for decl, line in zip(['length', 'transferred', 'primitive', 'traversal', 'least'], lines):
            need(line.startswith(f"'{name}.{decl}' ") and
                 line.split("' ", 1)[1] in {"does not depend on any axioms",
                 "depends on axioms: [propext, Classical.choice, Quot.sound]",
                 "depends on axioms: [propext, Quot.sound]", "depends on axioms: [propext]"}, line)
        check = subprocess.check_output(["leanchecker", "--verbose", name], text=True,
                                        env=env, stderr=subprocess.STDOUT)
        need(check.splitlines() == ["replaying " + name], check)
        print(check, end="", flush=True)
        reports.append(name)
    need(len(set(reports)) == len(reports) == len(selected), reports)


if __name__ == '__main__':
    main()
