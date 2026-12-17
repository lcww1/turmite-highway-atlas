import Order5x57
import Order5x112
import Order5x172
import Order5x174

/-! One sufficient length for all period-332 orders, up to block phase. -/

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability

namespace AllFour

def HasOrder (d : Second.Split 3) (M : Nat) :=
  ∃ (v : Word) (T : Nat) (F : Frame) (e : Second.Split 3),
    v.turns.length = M ∧ Primitive v ∧ Same (turns d) (turns e) ∧
    AlignedWalk v e T F ∧ Highway (fun i => orbit v (T+i)) 332 (twice F.unit)

theorem useOrder {d e : Second.Split 3} {M T : Nat} {F : Frame}
    (a : e = d ∨ e = d.flip)
    (b : ∃ v : Word, v.turns.length = M ∧ Primitive v ∧ AlignedWalk v e T F ∧
      Highway (fun i => orbit v (T+i)) (Lift.period 3) (twice F.unit)) : HasOrder d M := by
  obtain ⟨v,size,p,walk,hw⟩ := b
  exact ⟨v,T,F,e,size,p,(same_iff d e).mpr a,walk,hw⟩

theorem cases4 (d : Second.Split 3) :
    (Order5x57.split = d ∨ Order5x57.split = d.flip) ∨
    (Order5x112.split = d ∨ Order5x112.split = d.flip) ∨
    (Order5x172.split = d ∨ Order5x172.split = d.flip) ∨
    (Order5x174.split = d ∨ Order5x174.split = d.flip) := by
  cases d with
  | mk a b c A B C aa bb cc =>
    have a0 : a=0 := by omega
    have a1 : A=0 := by omega
    have b1 : B=1-b := by omega
    have c1 : C=3-c := by omega
    subst a A B C
    have hb : b = 0 ∨ b = 1 := by omega
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl <;>
      simp [Order5x57.split,Order5x112.split,Order5x172.split,Order5x174.split,
        Second.Split.flip]

theorem every_order (d : Second.Split 3) (M : Nat) (lo : 174 ≤ M) : HasOrder d M := by
  rcases cases4 d with h | h | h | h
  · exact useOrder h (Order5x57.every M (by omega))
  · exact useOrder h (Order5x112.every M (by omega))
  · exact useOrder h (Order5x172.every M (by omega))
  · exact useOrder h (Order5x174.every M lo)

#print axioms every_order
end AllFour
