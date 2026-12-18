from pathlib import Path
import sys
from combine10 import read

def build(base):
    rows=read(base/'bounds.csv')
    B=max(int(r['B']) for r in rows)
    assert len(rows)==189
    s="""import Diversity
import Direct10

/-! Fix the length first. Each k-bit payload selects a distinct primitive
word, with one extra letter reserved to prevent a proper power. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace Tails10

set_option maxHeartbeats 24000000
set_option maxRecDepth 10000

def Free (d : Second.Split 8) (k : Nat) :=
  ∃ (e : Second.Split 8) (T : Nat) (F : Frame), Same (turns d) (turns e) ∧ Diversity.Many e T F """+str(B)+""" k

theorem useBound {d e : Second.Split 8} {w : Word} {T B : Nat} {F : Frame}
    (a : e = d ∨ e = d.flip) (b : Lift.Entry w T F e) (c : Lift.Compatible 8 w)
    (u : ∀ p, FreeTurn.count w p T ≤ B) (l : FreeTurn.limit 8 ≤ B)
    (r : B < w.turns.length) (j : B ≤ """+str(B)+""") (k : Nat) : Free d k := by
  have h := Balance.raw b u l r
  have z : Covers w T """+str(B)+""" := fun i hi => Nat.lt_of_lt_of_le (Balance.covered u i hi) j
  exact ⟨e,T,F,(same_iff d e).mpr a,Diversity.many h c (Nat.le_trans l j) z k⟩

theorem any_payload (d : Second.Split 8) (k : Nat) : Free d k := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a1 : A=5-a := by omega
    have b1 : B=6-b := by omega
    have c1 : C=8-c := by omega
    subst A B C
    have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
    have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 := by omega
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
"""
    for j in range(378):
        i=min(j,377-j);r=rows[i]
        phase=int(r['a'])*63+int(r['b'])*9+int(r['c'])
        assert min(phase,377-phase)==i
        label=f'Bound{i:02}'
        s+=f"""    · exact useBound (e:={label}.split) (w:={label}.rule) (B:={r['B']}) (T:={r['time']}) (F:={label}.frame)
        (Or.{'inl' if phase==j else 'inr'} rfl) {label}.entered {label}.prefix_agrees
        {label}.bounded (by decide) (by rw [{label}.rule,Lift.length]; decide) (by decide) k
"""
    return s+"""
#print axioms any_payload
end Tails10
"""

if __name__=='__main__':Path('Tails10.lean').write_text(build(Path(sys.argv[1])))
