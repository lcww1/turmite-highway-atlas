import Conservation

/-! The two-step check just outside F and G, in any orientation.
The statements use physical blank-orbit clocks. No claim that the
hypotheses about the exterior follow from the protected tape. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Collar
open FreeTurn
variable {w : Word} {m T : Nat} {p : Cell} {s : Side}
set_option maxHeartbeats 3000000

def arrivals (w : Word) (p : Cell) (s : Side) : Nat → Nat
  | 0 => 0
  | i+1 => arrivals w p s i +
      if p = (orbit w i).cell ∧ (orbit w i).heading = s then 1 else 0

def out (w : Word) (p : Cell) (h : Side) : Nat → Nat
  | 0 => 0
  | i+1 => out w p h i +
      if p = (orbit w i).cell ∧ (orbit w (i+1)).heading = h then 1 else 0

local notation "L" => Parity.turnLeft
local notation "R" => Parity.turnRight

def axis (w : Word) (p : Cell) (s : Side) (T : Nat) :=
  ∀ i < T, p = (orbit w i).cell →
    (orbit w i).heading = s ∨ (orbit w i).heading = L (L s)

theorem account (a : axis w p s T) :
    out w p (L s) T + out w p (R s) T = FreeTurn.count w p T := by
  induction T with
  | zero => rfl
  | succ i ih =>
    have u := ih (fun j h => a j (by omega))
    rw [out,out,FreeTurn.count]
    by_cases e : p = (orbit w i).cell
    · rw [e] at u
      simp only [e,true_and,orbit,step,↓reduceIte]
      rcases a i (by omega) e with h | h <;>
        cases r : w.turns[(orbit w i).read]?.getD .left <;>
        cases s <;> simp [h,Parity.turn,Parity.turnLeft,Parity.turnRight] at * <;> omega
    · simp [e,u]

theorem receives (w : Word) (p : Cell) (s : Side) (T : Nat) :
    out w p s T ≤ FreeTurn.count w (neighbour p s) (T+1) := by
  induction T with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [out,FreeTurn.count]
    split
    · next h =>
      have b : neighbour p s = (orbit w (i+1)).cell := by
        rw [h.1,← h.2];rfl
      rw [ite_eq_left b];omega
    · omega

theorem once (c : Lift.Compatible m w) (b : FreeTurn.count w p T ≤ 2*m+2) (s : Side) :
    arrivals w p s T ≤ out w p (L s) T + if m < FreeTurn.count w p T then 1 else 0 := by
  induction T with
  | zero => simp [arrivals,out]
  | succ i ih =>
    rw [FreeTurn.count] at b
    have a := ih (by omega)
    rw [arrivals,out,FreeTurn.count]
    split
    · next h =>
      rw [ite_eq_left h.1] at b ⊢
      by_cases d : FreeTurn.count w p i = m
      · split at a <;> (repeat' split) <;> omega
      have y : FreeTurn.count w p i % (m+2) ≠ m := by
        by_cases k : FreeTurn.count w p i < m+2
        · rw [Nat.mod_eq_of_lt k];exact d
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
      have v := c (FreeTurn.count w p i) (by omega)
      rw [turn_rule,ite_eq_right y] at v
      have q : (orbit w (i+1)).heading = L s := by
        change Parity.turn (w.turns[(orbit w i).read]?.getD .left) (orbit w i).heading = _
        rw [State.read,← h.1,symbol,v,h.2];rfl
      rw [ite_eq_left ⟨h.1,q⟩];split at a <;> (repeat' split) <;> omega
    · split at a <;> (repeat' split) <;> omega

/-- s points south in the local frame. Apply once at (0,-5) and
once at (1,-4). The extra clock at the eastern neighbour includes
the endpoint, which in our applications is at H. -/
theorem forced (c : Lift.Compatible m w) (a : axis w p s T)
    (pre : FreeTurn.count w p T = 2*m+1)
    (south : m+1 ≤ arrivals w p s T)
    (east : FreeTurn.count w (neighbour p (L s)) (T+1) ≤ m) :
    out w p (R s) T = m+1 ∧ out w p (L s) T = m ∧ arrivals w p s T = m+1 := by
  have u := account a
  have v := receives w p (L s) T
  have z := once (p:=p) (T:=T) c (by omega) s
  split at z <;> omega

#print axioms forced
end TurmiteLean.Highways.SingleRight.Second.Atlas.Collar
