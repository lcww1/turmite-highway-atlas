import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall73x34327 73 0x7000001002000000000001002000000000000000000000000001000001000001002003000000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 23 "" 16384 5391
#last_grid gridSmall73x34327 runSmall73x34327

namespace Small73x34327
def rule := Lift.literal 72 [6, 14, 22, 30, 38, 45, 46, 47, 48, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 71]
def split : Second.Split 6 := ⟨2,4,1,1,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,7),.south⟩
def schedule := 0x7000001002000000000001002000000000000000000000000001000001000001002003000000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 73 schedule :=
  Lift.checked (k:=72) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 48, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=72) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 48, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 66, 67, 68, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 73 schedule 5391 (start 23) gridSmall73x34327 := runSmall73x34327

theorem grid : Lift.gate 73 28 23 frame split 34747
    (Carrier.stop 73 schedule gridSmall73x34327) = true := by decide +kernel

theorem entered : Lift.Entry rule 34747 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 34747 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=34747) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (34747+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=34747) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 34747 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small73x34327
