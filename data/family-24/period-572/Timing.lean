import Door
import ClockBound

/-! A first free read cannot fall on the approach or its continuation. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Peel
open Lift Reachability ClockBound
variable {m T : Nat} {F : Frame} {d : Split m} {w : Word}

theorem exposed (lo : 3 ≤ m) (c : Compatible m w) :
    FreeTurn.count w (orbit w (clock m)).cell (clock m) = FreeTurn.limit m := by
  have h {p : Cell} {s : Side} (a : FreeTurn.First w m (clock m) p s) :
      FreeTurn.count w (orbit w (clock m)).cell (clock m) = FreeTurn.limit m := by
    rw [a.2.1]
    exact a.2.2.2.1
  by_cases e : m=3
  · subst m;exact h (FreeTurn.first5 c)
  by_cases f : m=4
  · subst m;exact h (FreeTurn.first6 c)
  exact h (p:=(-1,-2)) (s:=.east) (by
    simp only [clock,ite_eq_right e,ite_eq_right f]
    exact FreeTurn.first_general (m+2) (by omega) c)

theorem after_entry (e : RawEntry w d T F) (c : Compatible m w) (i : Nat) :
    FreeTurn.count w (orbit w (T+i)).cell (T+i) < FreeTurn.limit m := by
  have a := Reachability.realised e.lift c
  let p := (run m (seed d) i).cell
  have z : zone p := seed_front d i
  rw [a.cell,total a,e.visits _ z]
  have b := cap d p (i+1)
  rw [age,Multiplicity.countAt,ite_eq_left (show p = _ from rfl)] at b
  change prior d p + Multiplicity.countAt d p i < 6*(m+2)-3
  omega

theorem safe_tail (e : RawEntry w d T F) (c : Compatible m w) (i : Nat)
    (h : T ≤ i + delay d) : FreeTurn.count w (orbit w i).cell i < FreeTurn.limit m := by
  by_cases b : i < T
  · exact protected_tail e c i b h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
    exact after_entry e c k

theorem earliest (e : RawEntry w d T F) (c : Compatible m w) :
    clock m + delay d < T := by
  apply Nat.lt_of_not_ge
  intro h
  have b := safe_tail e c (clock m) (by omega)
  rw [exposed (by have := d.aa;omega) c] at b
  exact Nat.lt_irrefl _ b

theorem fewer (e : RawEntry w d T F) (c : Compatible m w) :
    Covers w T (budget m (T-delay d)) := by
  intro i hi
  by_cases b : i < T-delay d
  · exact covered (by have := d.aa;omega) c (Nat.le_refl (T-delay d)) i b
  · exact Nat.lt_of_lt_of_le (safe_tail e c i (by omega)) (Nat.le_add_right _ _)

theorem encode (e : RawEntry w d T F) (c : Compatible m w) (k : Nat) :
    Diversity.Many d T F (budget m (T-delay d)) k :=
  Diversity.many e c (Nat.le_add_right _ _) (fewer e c) k

#print axioms safe_tail
#print axioms earliest
#print axioms encode
end TurmiteLean.Highways.SingleRight.Second.Atlas.Peel
