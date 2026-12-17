import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x66685 82 0x8000001002000000000000000001000000001000000000000000000001000000000001002003004000000000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 24 "" 16384 12589
#last_grid gridSmall82x66685 runSmall82x66685

namespace Small82x66685
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 52, 53, 54, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 80]
def split : Second.Split 7 := ⟨2,1,2,2,4,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,19),.west⟩
def schedule := 0x8000001002000000000000000001000000001000000000000000000001000000000001002003004000000000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 53, 54, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 53, 54, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 12589 (start 24) gridSmall82x66685 := runSmall82x66685

theorem grid : Lift.gate 82 21 24 frame split 67198
    (Carrier.stop 82 schedule gridSmall82x66685) = true := by decide +kernel

theorem entered : Lift.Entry rule 67198 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 67198 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=67198) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (67198+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=67198) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 67198 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x66685
