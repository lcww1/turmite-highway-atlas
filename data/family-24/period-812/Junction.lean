import NorthSupply

/-! Restrictions one cell earlier. Use west as the reference direction
at J, so the opposite arrivals are eastbound, and right goes north. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Collar
open FreeTurn
variable {m T : Nat} {w : Word} {p j : Cell} {s : Side}
local notation "L" => Parity.turnLeft
local notation "R" => Parity.turnRight

/-- The northward flow from J is the northbound input to V when
there is no start or finish on that edge. This equality and the
local approach flows are explicit hypotheses. -/
theorem upstream (h : 3 ≤ m) (c : Lift.Compatible m w)
    (a : axis w p s T) (aj : axis w j (R s) T)
    (south : arrivals w p s T = m+1)
    (west : out w p (R s) T = m+1 ∨ out w p (R s) T = m+3)
    (link : out w j (R (R s)) T = arrivals w p (L (L s)) T)
    (east : arrivals w j (L (L (R s))) T ≤ m+1)
    (load : FreeTurn.count w j T ≤ 3*m+4) :
    (arrivals w p (L (L s)) T = m ∧ out w p (R s) T = m+1) ∨
    (arrivals w p (L (L s)) T = m+3 ∧
      arrivals w j (L (L (R s))) T = m+1 ∧
      rightFrom w j (R s) T = 2 ∧ rightFrom w j (L (L (R s))) T = 0 ∧
      2*m+3 ≤ FreeTurn.count w j T) := by
  have q := supply h c a south west
  dsimp only at q
  have f := flow aj
  have b := firstTwo c aj load
  unfold due at b
  split at b <;> (try split at b) <;> omega

/-- With ordinary eastward supply, an excess requires reaching
at least the third right turn at J. -/
theorem thirdRight (h : 3 ≤ m) (c : Lift.Compatible m w)
    (a : axis w p s T) (aj : axis w j (R s) T)
    (south : arrivals w p s T = m+1)
    (west : out w p (R s) T = m+1 ∨ out w p (R s) T = m+3)
    (link : out w j (R (R s)) T = arrivals w p (L (L s)) T)
    (east : arrivals w j (L (L (R s))) T ≤ m)
    (extra : m < arrivals w p (L (L s)) T) :
    3*m+5 ≤ FreeTurn.count w j T := by
  apply Classical.byContradiction
  intro u
  have b := upstream h c a aj south west link (by omega) (by omega)
  omega

#print axioms upstream
#print axioms thirdRight
end TurmiteLean.Highways.SingleRight.Second.Atlas.Collar
