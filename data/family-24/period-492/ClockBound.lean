import Itinerary
import TurmiteLean.FirstLetter

/-! A finite clock budget bounds the number of free indices irrespective
of the carrier length. This applies even if the rule has wrapped. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.ClockBound
open Lift FreeTurn Reachability
variable {w : Word} {m T U : Nat} {d : Split m} {F : Frame}

def clock (m : Nat) := if m = 3 then 1034 else if m = 4 then 2112 else 268*(m+2)-231
def budget (m T : Nat) := limit m + (T-clock m+3)/4

theorem before (h : 3 ≤ m) (a : Compatible m w) : Covers w (clock m) (limit m) := by
  by_cases e : m = 3
  · subst m;exact (first5 a).1
  by_cases f : m = 4
  · subst m;exact (first6 a).1
  simp only [clock,ite_eq_right e,ite_eq_right f]
  exact (first_general (m+2) (by omega) a).1

theorem gap (w : Word) (i : Nat) :
    (orbit w i).cell ≠ (orbit w (i+1)).cell ∧
    (orbit w i).cell ≠ (orbit w (i+2)).cell ∧
    (orbit w i).cell ≠ (orbit w (i+3)).cell := by
  let x := (orbit w i).cell
  let h := (orbit w (i+1)).heading
  let a := w.turns[(orbit w (i+1)).read]?.getD .left
  let b := w.turns[(orbit w (i+2)).read]?.getD .left
  let u := neighbour x h
  let v := neighbour u (Parity.turn a h)
  change x ≠ u ∧ x ≠ v ∧ x ≠ neighbour v (Parity.turn b (Parity.turn a h))
  unfold v u
  generalize x = p
  generalize h = z
  generalize a = r
  generalize b = s
  cases z <;> cases r <;> cases s <;>
    simp [Parity.turn,Parity.turnLeft,Parity.turnRight,neighbour,Prod.ext_iff] <;> omega

theorem four (w : Word) (p : Cell) (i : Nat) :
    FreeTurn.count w p (i+4) ≤ FreeTurn.count w p i + 1 := by
  obtain ⟨a,b,c⟩ := gap w i
  obtain ⟨u,v,_⟩ := gap w (i+1)
  have t := (gap w (i+2)).1
  simp only [FreeTurn.count]
  grind

theorem closed (u : Covers w U (limit m)) (p : Cell) : FreeTurn.count w p U ≤ limit m := by
  induction U with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [FreeTurn.count]
    split
    · next e => subst p;exact u i (by omega)
    · simpa using ih (fun j l => u j (by omega))

theorem after (u : Covers w U (limit m)) (p : Cell) (k : Nat) :
    FreeTurn.count w p (U+4*k) ≤ limit m + k := by
  induction k with
  | zero => exact closed u p
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact Nat.le_trans (four _ _ _) (Nat.succ_le_succ ih)

theorem mono (w : Word) (p : Cell) {i j : Nat} (h : i ≤ j) : FreeTurn.count w p i ≤ FreeTurn.count w p j := by
  induction j with
  | zero => have : i = 0 := (by omega);subst i;exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · exact e ▸ Nat.le_refl _
    · rw [FreeTurn.count]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem covered (h : 3 ≤ m) (a : Compatible m w) (le : T ≤ U) :
    Covers w T (budget m U) := by
  intro i hi
  let p := (orbit w i).cell
  let k := (U-clock m+3)/4
  have u := after (before h a) p k
  have v := mono w p (i:=i+1) (j:=clock m+4*k) (by unfold k;omega)
  have l : FreeTurn.count w p (i+1) = FreeTurn.count w p i + 1 := by simp [FreeTurn.count,p]
  rw [l] at v
  exact Nat.le_trans v u

theorem bounded (g : Itinerary.Goal s d T F) (a : Itinerary.Local s m T)
    (le : T ≤ U) (k : Nat) : Diversity.Many d T F (budget m U) k := by
  have p : 0 < limit m + T := by unfold limit;omega
  obtain ⟨c,r⟩ := Itinerary.arrives (Itinerary.implement (Itinerary.local_compiles a) p) g
  have h : 3 ≤ m := by have := d.aa;omega
  exact Diversity.many r c (Nat.le_add_right _ _) (covered h c le) k

/-- One explicit length captures all raw entrances by a deadline.
The fixed clock and frame are preserved. Primitivity is optional here. -/
theorem exact_width (d : Split m) (T U : Nat) (F : Frame) (le : T ≤ U) :
    (∃ w, Compatible m w ∧ RawEntry w d T F) ↔
    ∃ v, v.turns.length = budget m U ∧ Compatible m v ∧ RawEntry v d T F := by
  constructor
  · rintro ⟨w,c,e⟩
    have l : 3 ≤ m := by have := d.aa;omega
    have a := covered l c le
    have p : 0 < budget m U := by unfold budget limit;omega
    obtain ⟨g,r⟩ := Itinerary.from_orbit c e
    have b : ∀ j t, Itinerary.Request (Itinerary.actual w) m T j t → j < budget m U := by
      intro j t q
      rcases q with ⟨z,_⟩|⟨i,hi,rfl,_⟩
      · exact Nat.lt_of_lt_of_le z (Nat.le_add_right _ _)
      · have y := Itinerary.follows_actual w T i (by omega)
        have z := a i hi
        rw [y.1,y.2.2] at z
        exact z
    have h : Itinerary.Consistent (Itinerary.actual w) m T (budget m U) := by
      intro i j x y e f eq
      rw [Nat.mod_eq_of_lt (b _ _ e), Nat.mod_eq_of_lt (b _ _ f)] at eq
      subst j
      exact (r _ _ e).symm.trans (r _ _ f)
    obtain ⟨v,len,z⟩ := (Itinerary.criterion p).mpr h
    exact ⟨v,len,Itinerary.arrives z g⟩
  · rintro ⟨v,_,a⟩
    exact ⟨v,a⟩

#print axioms exact_width
#print axioms covered
#print axioms bounded
end TurmiteLean.Highways.SingleRight.Second.Atlas.ClockBound
