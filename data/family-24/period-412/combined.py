"""Assemble a theorem for all 30 choices of the initial block."""
from choose412 import read
from pathlib import Path
import sys

def assemble(base):
    fixed=read(base/"fixed.csv")
    caps=read(base/"bounds.csv")
    assert [int(x["order"]) for x in fixed]==[int(x["order"]) for x in caps]==list(range(15))
    words=['Small55x'+r['path'] for r in fixed]
    labels=[f'Bound{i:02}' for i in range(15)]
    limit=max(int(x['threshold'])for x in caps)
    text=''.join('import '+n+'\n' for n in words+labels)
    text+="""
/-! Every order of the 29-right family at reference length six,
at a single common rule length and throughout an infinite interval. -/

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace AllFifteen

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def HasOrder (d : Second.Split 4) (M : Nat) :=
  ∃ (v : Word) (T : Nat) (F : Frame) (e : Second.Split 4),
    v.turns.length = M ∧ Primitive v ∧ Same (turns d) (turns e) ∧
    AlignedWalk v e T F ∧ Highway (fun i => orbit v (T+i)) 412 (twice F.unit)

theorem useOrder {d e : Second.Split 4} {M T : Nat} {F : Frame}
    (a : e = d ∨ e = d.flip)
    (b : ∃ v : Word, v.turns.length = M ∧ Primitive v ∧ AlignedWalk v e T F ∧
      Highway (fun i => orbit v (T+i)) (Lift.period 4) (twice F.unit)) : HasOrder d M := by
  obtain ⟨v,size,p,walk,hw⟩ := b
  exact ⟨v,T,F,e,size,p,(same_iff d e).mpr a,walk,hw⟩
"""
    for k,(w,b) in enumerate(zip(words,labels)):
        y,z=divmod(k,5)
        text+=f"""
def rep{k} : Second.Split 4 := ⟨0,{y},{z},1,{2-y},{4-z},rfl,rfl,rfl⟩

theorem cover{k} (d : Second.Split 4) (h : d = rep{k} ∨ d = rep{k}.flip)
    (M : Nat) (size : M = 55 ∨ {limit} ≤ M) : HasOrder d M := by
  rcases size with rfl | le
  · refine useOrder (e:={w}.split) (F:={w}.frame) (T:={fixed[k]['time']}) ?_
      ⟨{w}.rule, rfl, {w}.primitive, {w}.aligned, {w}.least⟩
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
  · refine useOrder ?_ ({b}.every M (by omega))
    rcases h with rfl | rfl <;> first | left; rfl | right; rfl
"""
    text+="""
theorem every_order (d : Second.Split 4) (M : Nat)
    (size : M = 55 ∨ """+str(limit)+""" ≤ M) : HasOrder d M := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a1 : A=1-a := by omega
    have b1 : B=2-b := by omega
    have c1 : C=4-c := by omega
    subst A B C
    have ha : a = 0 ∨ a = 1 := by omega
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl | rfl
"""
    for i in range(30):
        text+=f"    · exact cover{min(i,29-i)} _ (Or.{'inl' if i<15 else 'inr'} rfl) _ size\n"
    return text+"""
#print axioms every_order
end AllFifteen
"""

if __name__=="__main__":
    Path("AllFifteen.lean").write_text(assemble(Path(sys.argv[1])))
