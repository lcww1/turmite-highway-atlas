import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x37456 82 0x8009000000001000000000001000000000000000000000000000000000000001000001002003004005000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 19 "" 16384 6820
#last_grid gridSmall82x37456 runSmall82x37456

namespace Small82x37456
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 53, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79]
def split : Second.Split 7 := ⟨3,2,2,1,3,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(3,-18),.south⟩
def schedule := 0x8009000000001000000000001000000000000000000000000000000000000001000001002003004005000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 53, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 53, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 6820 (start 19) gridSmall82x37456 := runSmall82x37456

theorem grid : Lift.gate 82 13 19 frame split 37945
    (Carrier.stop 82 schedule gridSmall82x37456) = true := by decide +kernel

theorem entered : Lift.Entry rule 37945 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 37945 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=37945) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (37945+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=37945) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 37945 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x37456
