import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x12698 82 0x1000001002003000001000001000001002000001000001002003000001002003004000000000001000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 11 "" 16384 1551
#last_grid gridSmall82x12698 runSmall82x12698

namespace Small82x12698
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 54, 55, 56, 61, 65, 67, 70, 72, 74, 78, 80, 81]
def split : Second.Split 7 := ⟨4,4,7,0,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1000001002003000001000001000001002000001000001002003000001002003004000000000001000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 54, 55, 56, 61, 65, 67, 70, 72, 74, 78, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 54, 55, 56, 61, 65, 67, 70, 72, 74, 78, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 1551 (start 11) gridSmall82x12698 := runSmall82x12698

theorem grid : Lift.gate 82 13 11 frame split 13163
    (Carrier.stop 82 schedule gridSmall82x12698) = true := by decide +kernel

theorem entered : Lift.Entry rule 13163 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 13163 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=13163) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (13163+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=13163) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 13163 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x12698
