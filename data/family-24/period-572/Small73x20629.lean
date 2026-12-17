import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall73x20629 73 0x1000001000001002000000000001000000000001002000001002000000001000000001002000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 18 "" 16384 2731
#last_grid gridSmall73x20629 runSmall73x20629

namespace Small73x20629
def rule := Lift.literal 72 [6, 14, 22, 30, 38, 46, 49, 50, 52, 53, 56, 59, 60, 61, 63, 64, 65, 68, 70, 72]
def split : Second.Split 6 := ⟨1,2,1,2,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,-14),.east⟩
def schedule := 0x1000001000001002000000000001000000000001002000001002000000001000000001002000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 73 schedule :=
  Lift.checked (k:=72) (rs:=[6, 14, 22, 30, 38, 46, 49, 50, 52, 53, 56, 59, 60, 61, 63, 64, 65, 68, 70, 72]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=72) (rs:=[6, 14, 22, 30, 38, 46, 49, 50, 52, 53, 56, 59, 60, 61, 63, 64, 65, 68, 70, 72]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 73 schedule 2731 (start 18) gridSmall73x20629 := runSmall73x20629

theorem grid : Lift.gate 73 15 18 frame split 21084
    (Carrier.stop 73 schedule gridSmall73x20629) = true := by decide +kernel

theorem entered : Lift.Entry rule 21084 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 21084 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=21084) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (21084+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=21084) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 21084 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small73x20629
