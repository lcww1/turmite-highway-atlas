import GateEast

/-! Northward supply at V, the exterior predecessor of G. The local
southward and westward flows are hypotheses. There is no assumed cap
on the number of visits to V. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Collar
open FreeTurn
variable {m T : Nat} {w : Word} {p : Cell} {s : Side}
local notation "L" => Parity.turnLeft
local notation "R" => Parity.turnRight
set_option maxHeartbeats 5000000

def choice (w : Word) (i : Nat) := w.turns[(orbit w i).read]?.getD .left

def rightFrom (w : Word) (p : Cell) (s : Side) : Nat → Nat
  | 0 => 0
  | i+1 => rightFrom w p s i +
      if p = (orbit w i).cell ∧ (orbit w i).heading = s ∧ choice w i = .right then 1 else 0

theorem flow (a : axis w p s T) :
    arrivals w p s T + arrivals w p (L (L s)) T = FreeTurn.count w p T ∧
    out w p (R s) T + rightFrom w p (L (L s)) T =
       arrivals w p (L (L s)) T + rightFrom w p s T := by
  induction T with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨u,v⟩ := ih (fun j h => a j (by omega))
    rw [arrivals,arrivals,out,rightFrom,rightFrom,FreeTurn.count]
    by_cases e : p = (orbit w i).cell
    · have y : (orbit w (i+1)).heading = Parity.turn (choice w i) (orbit w i).heading := rfl
      simp only [y,and_iff_right e,ite_eq_left e]
      rcases a i (by omega) e with h | h <;>
        cases r : choice w i <;> cases s <;>
          simp [h,Parity.turn,Parity.turnLeft,Parity.turnRight] at u v ⊢ <;> omega
    · simp [e,u,v]

def due (m b : Nat) := if b ≤ m then 0 else if b ≤ 2*m+2 then 1 else 2

private theorem nextDue (m b : Nat) (h : b < 3*m+4) :
    due m (b+1) = due m b + if b % (m+2) = m then 1 else 0 := by
  have q : b % (m+2) = m ↔ b = m ∨ b = 2*m+2 := by
    by_cases u : b < m+2
    · rw [Nat.mod_eq_of_lt u];omega
    rw [Nat.mod_eq_sub_mod (by omega)]
    by_cases v : b-(m+2) < m+2
    · rw [Nat.mod_eq_of_lt v];omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  unfold due
  split <;> (repeat' split) <;> omega

theorem firstTwo (c : Lift.Compatible m w) (a : axis w p s T)
    (b : FreeTurn.count w p T ≤ 3*m+4) :
    rightFrom w p s T + rightFrom w p (L (L s)) T = due m (FreeTurn.count w p T) := by
  induction T with
  | zero => simp [rightFrom,due,FreeTurn.count]
  | succ i ih =>
    rw [FreeTurn.count] at b
    have u := ih (fun j h => a j (by omega)) (by omega)
    rw [rightFrom,rightFrom,FreeTurn.count]
    by_cases e : p = (orbit w i).cell
    · rw [ite_eq_left e] at b
      have v := c (FreeTurn.count w p i) (by omega)
      rw [turn_rule] at v
      have q : choice w i = if FreeTurn.count w p i % (m+2) = m then .right else .left := by
        rw [choice,State.read,← e,symbol];exact v
      simp only [ite_eq_left e,and_iff_right e,q]
      rw [nextDue _ _ (by omega)]
      have d : s ≠ L (L s) := by cases s <;> decide
      rcases a i (by omega) e with r | r <;>
        rw [r] <;> split <;> simp [d,Ne.symm d] <;> omega
    · simp [e,u]

/-- Before a third right turn the westward cap would already have failed. -/
theorem limited (h : 3 ≤ m) (c : Lift.Compatible m w) (a : axis w p s T)
    (south : arrivals w p s T ≤ m+1) (west : out w p (R s) T ≤ m+3) :
    FreeTurn.count w p T < 3*m+4 := by
  induction T with
  | zero => simp [FreeTurn.count]
  | succ i ih =>
    have u := ih (fun j hj => a j (by omega)) (by rw [arrivals] at south;omega)
      (by rw [out] at west;omega)
    have b : FreeTurn.count w p (i+1) ≤ 3*m+4 := by rw [FreeTurn.count];split <;> omega
    have e := firstTwo c a b
    have f := flow a
    unfold due at e
    split at e <;> (try split at e) <;> omega

/-- s points south. Count northbound arrivals before H, including
the initial heading if the head itself starts at V. -/
theorem supply (h : 3 ≤ m) (c : Lift.Compatible m w) (a : axis w p s T)
    (south : arrivals w p s T = m+1)
    (west : out w p (R s) T = m+1 ∨ out w p (R s) T = m+3) :
    let N := arrivals w p (L (L s)) T
    let W := out w p (R s) T
    let r := rightFrom w p s T
    let q := rightFrom w p (L (L s)) T
    (N=m ∧ W=m+1 ∧ r=1 ∧ q=0) ∨
    (N=m+3 ∧ W=m+1 ∧ r=0 ∧ q=2) ∨
    (N=m+3 ∧ W=m+3 ∧ r=1 ∧ q=1) ∨
    (N=m+5 ∧ W=m+3 ∧ r=0 ∧ q=2) := by
  have b := limited h c a (by omega) (by omega)
  have e := firstTwo c a (by omega)
  have f := flow a
  dsimp only
  unfold due at e
  split at e <;> (try split at e) <;> omega

#print axioms flow
#print axioms firstTwo
#print axioms limited
#print axioms supply
end TurmiteLean.Highways.SingleRight.Second.Atlas.Collar
