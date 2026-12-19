import Shield
import Snap844

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine Reachability
namespace Block844
open Snap844
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem rays : Shield.check (2,-2) 26 844 72 cells first half finalGrid = true := by decide +kernel

/-- Agreement uses the first 293 unwrapped letters of the cyclic spelling. -/
theorem permanent (v : Word) (agree : Agrees rule v 293) :
    Highway (fun i => orbit v (201811+i)) 844 (2,-2) ∧
    ∀ t, FreeTurn.count v (orbit v t).cell t < 293 :=
  Shield.protect (D:=(2,-2)) (P:=844) (T:=201811) (by decide) (by decide)
    (by rw [rule,Lift.length]; decide)
    bounded begin_state half_state end_state rays agree

theorem blocked (v : Word) (agree : Agrees rule v 293) (t : Nat) (d : Cell) :
    ¬ PathFrom (orbit v) t 1212 d :=
  Shield.excludes (D:=(2,-2)) (T:=201811) (P:=844) (permanent v agree).1 (by intro z; dsimp; omega) t d

#print axioms rays
#print axioms permanent
#print axioms blocked
end Block844
