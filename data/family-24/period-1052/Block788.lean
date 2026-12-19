import Shield
import Snap788

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine Reachability
namespace Block788
open Snap788
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem rays : Shield.check (2,-2) 30 788 72 cells first half finalGrid = true := by decide +kernel

/-- Agreement uses the first 259 unwrapped letters of the cyclic spelling. -/
theorem permanent (v : Word) (agree : Agrees rule v 259) :
    Highway (fun i => orbit v (186323+i)) 788 (2,-2) ∧
    ∀ t, FreeTurn.count v (orbit v t).cell t < 259 :=
  Shield.protect (D:=(2,-2)) (P:=788) (T:=186323) (by decide) (by decide)
    (by rw [rule,Lift.length]; decide)
    bounded begin_state half_state end_state rays agree

theorem blocked (v : Word) (agree : Agrees rule v 259) (t : Nat) (d : Cell) :
    ¬ PathFrom (orbit v) t 1132 d :=
  Shield.excludes (D:=(2,-2)) (T:=186323) (P:=788) (permanent v agree).1 (by intro z; dsimp; omega) t d

#print axioms rays
#print axioms permanent
#print axioms blocked
end Block788
