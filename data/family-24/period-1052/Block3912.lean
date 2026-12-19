import Shield
import Snap3912

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine Reachability
namespace Block3912
open Snap3912
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem rays : Shield.check (-4,-4) 33 3912 72 cells first half finalGrid = true := by decide +kernel

/-- Agreement uses the first 299 unwrapped letters of the cyclic spelling. -/
theorem permanent (v : Word) (agree : Agrees rule v 299) :
    Highway (fun i => orbit v (199198+i)) 3912 (-4,-4) ∧
    ∀ t, FreeTurn.count v (orbit v t).cell t < 299 :=
  Shield.protect (D:=(-4,-4)) (P:=3912) (T:=199198) (by decide) (by decide)
    (by rw [rule,Lift.length]; decide)
    bounded begin_state half_state end_state rays agree

theorem blocked (v : Word) (agree : Agrees rule v 299) (t : Nat) (d : Cell) :
    ¬ PathFrom (orbit v) t 1212 d :=
  Shield.excludes (D:=(-4,-4)) (T:=199198) (P:=3912) (permanent v agree).1 (by intro z; dsimp; omega) t d

#print axioms rays
#print axioms permanent
#print axioms blocked
end Block3912
