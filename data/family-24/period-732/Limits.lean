import Collar

/-! Local restrictions on the two receiving cells. For the last
theorem the incoming and outgoing counts are hypotheses. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Collar
open FreeTurn
local notation "L" => Parity.turnLeft
local notation "R" => Parity.turnRight

/-- An excess westward flow needs at least 2m+3 visits at the
exterior predecessor. This theorem uses the actual blank orbit. -/
theorem excess {m T : Nat} {w : Word} {p : Cell} {s : Side}
    (c : Lift.Compatible m w) (a : axis w p s T)
    (south : m+1 ≤ arrivals w p s T) (high : m+3 ≤ out w p (R s) T) :
    2*m+3 ≤ FreeTurn.count w p T := by
  apply Classical.byContradiction
  intro low
  have u := account a
  have v := once (p:=p) (T:=T) c (by omega) s
  split at v <;> omega

/-- At an inlet directed west, a left turn exits south. A right
turn from the opposite direction also exits south. Each inlet
cell in the short target has two right turns. -/
theorem range (m westL westR eastR : Nat) (allR : westR + eastR = 2)
    (exitS : westL + eastR = m+1) :
    westL + westR + 1 = m ∨ westL + westR = m+1 ∨ westL + westR = m+3 := by
  omega

/-- The cell immediately west of G receives m+1 southbound visits.
Only the two right turns can change its eastward output. -/
theorem second (m westL westR eastR southL southR northR : Nat)
    (allR : westR + eastR = 2) (exitS : westL + eastR = m+1)
    (otherR : southR + northR = 2) (otherS : southL + southR = m+1)
    (mass : westL + westR + (southL + northR) = 2*(m+2)) :
    westL + westR = m+1+2*southR ∧ (westL + westR = m+1 ∨ westL + westR = m+3) := by
  omega

#print axioms excess
#print axioms range
#print axioms second
end TurmiteLean.Highways.SingleRight.Second.Atlas.Collar
