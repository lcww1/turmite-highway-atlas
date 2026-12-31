"""Generate and check the seven changed approaches at length 182 in a scratch tree."""
import os
from pathlib import Path
import subprocess
import sys
from verify import HERE, rows, play, need

sys.path.insert(0, str(HERE.parent))
import proof812


def theorem(r, ref, prefix):
    i = int(r["order"])
    w = prefix[:int(r["keep"])] + r["suffix"]
    t = int(r["time"])
    peak = play(w, t, ref)
    need(len(w) == 182, i)
    old, src = proof812.script(dict(ref, rule=w, threshold=peak, time=t, certified_from=t))
    name = f"Short182x{i:03d}"
    # The peak exceeds 182. Transfer the wrapped word, omitting any claim
    # that *this history* can be extended continuously from 182.
    body = src.split("theorem every (")[0].replace(old, name)
    body += """theorem length : witness.turns.length = 182 := by
  rw [witness, Lift.length]
#print axioms length
#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
end """ + name + "\n"
    return name, body


def main():
    need(Path("CheckPrefix.olean").exists(), "build CheckPrefix in a scratch tree first")
    ref = rows(HERE.parent / 'fixed11.csv')
    prefixes = rows(HERE.parent / 'lengths.csv')
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env["LEAN_PATH"] = os.getcwd() + os.pathsep + env.get("LEAN_PATH", "")
    reports = []
    for r in rows(HERE / "replacements.csv"):
        if r['length'] != '182':
            continue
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
    need(len(set(reports)) == len(reports) == 7, reports)


if __name__ == '__main__':
    main()
