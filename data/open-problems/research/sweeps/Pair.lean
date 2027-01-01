import East
import Windows

/-! Crossing one column after a long interval strictly to its west. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Velocity.East
open Memory

variable {w : Word} {s : State}

/-- No condition on the width of a strip or the neighbouring paint. -/
def Pairs (w : Word) (s : State) :=
  ∀ D : ℕ, ∃ t : ℕ, D ≤ t ∧ X w s t < X w s (t+2) ∧
    ∀ i, t-D ≤ i → i < t → X w s i < X w s t

theorem pairs_force_plateaux (both : Mixed w) (valid : Valid w s) (paint : Painted s)
    (pairs : Pairs w s) : LongPlateaux w s := by
  apply stale_passages both valid paint
  intro D N
  obtain ⟨t,ht,cross,before⟩ := pairs (D+N+1)
  have face : dir w s t = .east := by
    have near := before (t-1) (by omega) (by omega)
    have h : X w s t ≤ X w s (t-1+1) := by
      rw [Nat.sub_add_cancel (show 1 ≤ t by omega)]
    have e := (arrival near h).2
    rwa [Nat.sub_add_cancel (show 1 ≤ t by omega)] at e
  have same : X w s (t+1) = X w s t := by
    unfold X
    rw [next_pos,next_dir,face]
    cases letter w (old w s t) <;> rfl
  have distinct : pos w s (t+1) ≠ pos w s t := by
    intro e
    have y := congrArg Prod.snd e
    rw [next_pos,next_dir,face] at y
    cases q : letter w (old w s t)
    · rw [q] at y
      change (pos w s t).2 + 1 = (pos w s t).2 at y
      omega
    · rw [q] at y
      change (pos w s t).2 - 1 = (pos w s t).2 at y
      omega
  have read : old w s t ≠ 0 ∨ old w s (t+1) ≠ 0 := by
    by_contra! h
    have west : dir w s (t+2) = .west := by
      rw [next_dir,next_dir,face,h.1,h.2]
      cases letter w 0 <;> rfl
    have back : X w s (t+2) = X w s (t+1) - 1 := by
      unfold X
      rw [next_pos,west]
      rfl
    omega
  rcases read with read | read
  · refine ⟨t-D,by omega,t,by omega,read,fun i lo hi e => ?_⟩
    have smaller := before i (by omega) hi
    unfold X at smaller
    rw [e] at smaller
    exact lt_irrefl _ smaller
  · refine ⟨t-D,by omega,t+1,by omega,read,fun i lo hi e => ?_⟩
    by_cases eq : i = t
    · subst i
      exact distinct e.symm
    have smaller := before i (by omega) (by omega)
    unfold X at smaller same
    rw [e,same] at smaller
    exact lt_irrefl _ smaller

#print axioms pairs_force_plateaux
end TurmiteLean.Highways.Velocity.East
