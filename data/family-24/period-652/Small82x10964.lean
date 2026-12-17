import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x10964 82 0x1002000000000000000000000001002000000000001000000001000001000000001002003000001000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 11 "" 16384 1303
#last_grid gridSmall82x10964 runSmall82x10964

namespace Small82x10964
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 54, 58, 59, 61, 63, 64, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 80, 81]
def split : Second.Split 7 := ⟨4,5,7,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1002000000000000000000000001002000000000001000000001000001000000001002003000001000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 54, 58, 59, 61, 63, 64, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 54, 58, 59, 61, 63, 64, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 1303 (start 11) gridSmall82x10964 := runSmall82x10964

theorem grid : Lift.gate 82 13 11 frame split 11139
    (Carrier.stop 82 schedule gridSmall82x10964) = true := by decide +kernel

theorem entered : Lift.Entry rule 11139 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 11139 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=11139) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (11139+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=11139) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 11139 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x10964
