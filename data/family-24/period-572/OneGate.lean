import Door

/-! Moving the phase forward by one block lets every order use the
short approach. Its turn sequence is independent of the split. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Peel
open Lift Reachability
variable {m T : Nat} {F : Frame} {d : Split m} {w : Word}

theorem change_phase (a : AlignedWalk w d T F) :
    AlignedWalk w d.flip (T + Second.time d) F.next := by
  have r (i : Nat) := follow_forever (propagate (seed_entry d)).1 i
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [Nat.add_assoc,a.cell,run_add,(r i).1.cell,Frame.place_next,Frame.place_next]
    simp [origin,Frame.place]
  · intro i
    rw [Nat.add_assoc,a.face,run_add,(r i).1.heading]
    rfl
  · intro i
    rw [Nat.add_assoc,a.turns,run_add,(r i).2]

theorem exchange (d : Split m) (w : Word) :
    (∃ T F, AlignedWalk w d T F) ↔ ∃ T F, AlignedWalk w d.flip T F := by
  constructor
  · rintro ⟨T,F,a⟩; exact ⟨_,_,change_phase a⟩
  · rintro ⟨T,F,a⟩; exact ⟨_,_,change_phase a⟩

/-- Prefer the smaller c. In the equal case either phase works. -/
def chooseC (d : Split m) := if d.c ≤ d.C then d else d.flip

theorem low (d : Split m) : (chooseC d).c < m := by
  have h := d.aa
  have c := d.cc
  unfold chooseC
  split <;> (try simp only [Split.flip]) <;> omega

theorem one_gate (d : Split m) (w : Word) :
    (∃ T F, AlignedWalk w d T F) ↔ Compatible m w ∧
       ∃ U F, Site w F U ((2,-3),.north) (s14 (chooseC d)) := by
  have h : (∃ T F, AlignedWalk w d T F) ↔ ∃ T F, AlignedWalk w (chooseC d) T F := by
    unfold chooseC
    split
    · exact Iff.rfl
    · exact exchange d w
  rw [h,realise]
  simp only [approach,earlier,low,ite_true]

theorem outside :
    zone (2,-3) ∧ ¬ zone (2,-4) ∧ zone (-3,-4) ∧ ¬ zone (-3,-5) := by decide

#print axioms change_phase
#print axioms one_gate
end TurmiteLean.Highways.SingleRight.Second.Atlas.Peel
