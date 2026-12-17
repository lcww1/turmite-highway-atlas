import TurmiteLean.Reachability

/-! A single blank orbit cannot supply two different traversal orders
in the same reference family. Different witness clocks are allowed. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.UniqueOrder
open Reachability Lift
variable {w : Word} {p m T U : Nat} {z : Cell} {F G : Frame} {d e : Split m}

theorem append (w : Word) (t a b : Nat) :
    actions w t (a+b) = actions w t a ++ actions w (t+a) b := by
  induction b with
  | zero => simp [actions]
  | succ i h => rw [Nat.add_succ,actions,h,actions,List.append_assoc,Nat.add_assoc]

theorem slide (a : Highway (fun i => orbit w (T+i)) p z) (r j : Nat) :
    actions w (T+r+p) j = actions w (T+r) j := by
  induction j with
  | zero => rfl
  | succ j h =>
    have b : (orbit w (T+r+p+j)).read = (orbit w (T+r+j)).read := by
      rw [show T+r+p+j = T+(r+j+p) by omega,show T+r+j = T+(r+j) by omega]
      exact a.events.read (r+j)
    rw [actions,actions,h,b]

theorem later (a : Highway (fun i => orbit w (T+i)) p z) (r : Nat) :
    Cut (actions w T p) (actions w (T+r) p) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases h : r < p
    · refine ⟨actions w T r,actions w (T+r) (p-r),?_,?_⟩
      · rw [← append,Nat.add_sub_cancel' (Nat.le_of_lt h)]
      · calc
          _ = actions w (T+r) ((p-r)+r) := by rw [Nat.sub_add_cancel (by omega)]
          _ = _ := by
            rw [append,show T+r+(p-r)=T+0+p by omega,slide a,Nat.add_zero]
    · have := a.positive
      rw [show T+r=T+(r-p)+p by omega,slide a]
      exact ih (r-p) (by omega)

theorem unique_entry (a : Lift.Entry w T F d) (b : Lift.Entry w U G e)
    (c : Compatible m w) : e = d ∨ e = d.flip := by
  apply (same_iff _ _).mp
  left
  rw [← order a c,← order b c]
  by_cases h : T ≤ U
  · have r := later (carried a c) (U-T)
    rwa [Nat.add_sub_cancel' h] at r
  · have r := later (carried b c) (T-U)
    rw [Nat.add_sub_cancel' (show U ≤ T by omega)] at r
    obtain ⟨x,y,f,g⟩ := r
    exact ⟨y,x,g,f⟩

theorem unique (a : AlignedWalk w d T F) (b : AlignedWalk w e U G) :
    e = d ∨ e = d.flip := by
  obtain ⟨_,x⟩ := attained a
  obtain ⟨_,y⟩ := attained b
  exact unique_entry x.lift y.lift a.compatible

#print axioms unique
end TurmiteLean.Highways.SingleRight.Second.Atlas.UniqueOrder
