import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall73x95382 73 0x1002003000000000001000001000001002003000001002003000000000001000000001000001002003004005006007008000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 42 "" 16384 15794
#last_grid gridSmall73x95382 runSmall73x95382

namespace Small73x95382
def rule := Lift.literal 72 [6, 14, 22, 30, 38, 47, 49, 50, 52, 53, 54, 58, 62, 64, 66, 67, 68, 72]
def split : Second.Split 6 := ⟨1,3,3,2,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(4,23),.north⟩
def schedule := 0x1002003000000000001000001000001002003000001002003000000000001000000001000001002003004005006007008000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 73 schedule :=
  Lift.checked (k:=72) (rs:=[6, 14, 22, 30, 38, 47, 49, 50, 52, 53, 54, 58, 62, 64, 66, 67, 68, 72]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=72) (rs:=[6, 14, 22, 30, 38, 47, 49, 50, 52, 53, 54, 58, 62, 64, 66, 67, 68, 72]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 73 schedule 15794 (start 42) gridSmall73x95382 := runSmall73x95382

theorem grid : Lift.gate 73 13 42 frame split 95839
    (Carrier.stop 73 schedule gridSmall73x95382) = true := by decide +kernel

theorem entered : Lift.Entry rule 95839 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 95839 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=95839) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (95839+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=95839) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 95839 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small73x95382
