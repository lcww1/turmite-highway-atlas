import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x18392 82 0x1002000001002000001000001002003000001000001002003000000000001000000001002000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 16 "" 16384 2740
#last_grid gridSmall82x18392 runSmall82x18392

namespace Small82x18392
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 55, 58, 59, 61, 62, 63, 67, 69, 73, 75, 78, 81]
def split : Second.Split 7 := ⟨1,3,3,3,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-16),.south⟩
def schedule := 0x1002000001002000001000001002003000001000001002003000000000001000000001002000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 58, 59, 61, 62, 63, 67, 69, 73, 75, 78, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 58, 59, 61, 62, 63, 67, 69, 73, 75, 78, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 2740 (start 16) gridSmall82x18392 := runSmall82x18392

theorem grid : Lift.gate 82 13 16 frame split 18921
    (Carrier.stop 82 schedule gridSmall82x18392) = true := by decide +kernel

theorem entered : Lift.Entry rule 18921 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 18921 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=18921) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (18921+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=18921) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 18921 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x18392
