"""A third common continuation and a cyclically shortened version."""
import csv,sys
from pathlib import Path
from five import source
def generate(d):
    r=next(csv.DictReader((d/'variant.csv').open()))
    s=source(d,r).replace('Plus181','Via479').replace('Five181','Third')
    z=s[:s.index('end Third')]
    assert r['rule'][293:]=='LLLLLLL'
    z+="""
-- In the shorter spelling the first seven leading left turns supply
-- the final seven reads when the rule wraps.
def cut (n : Nat) : Word :=
  ⟨(List.range (6*n-3+200)).map (bit n), by
    intro h
    have t := congrArg List.length h
    simp at t⟩

theorem length_cut (n : Nat) : (cut n).turns.length = 6*n-3+200 := by simp [cut]
"""
    for n in range(12,17):
        b=s[s.index(f'theorem at{n}'):s.index(f'#print axioms at{n}')]
        b=b.replace(f'at{n} (k : Nat)',f'cut{n}').replace(f'common {n} k',f'cut {n}').replace(f'common {n} 0',f'cut {n}')
        b=b.replace('(preserves (by decide) a k)','a').replace('prim k (Completion.checked (by decide +kernel)) (by decide +kernel) (by decide)','Completion.checked (by decide +kernel)')
        z+='\n'+b+f'#print axioms cut{n}\n'
    return z+'end Third\n'
if __name__=='__main__':Path("Third.lean").write_text(generate(Path(sys.argv[1])))
