import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall73x15242 73 0x1000000001002000001000001002003004005000001002000000000000000001000001000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 21 "" 16384 2370
#last_grid gridSmall73x15242 runSmall73x15242

namespace Small73x15242
def rule := Lift.literal 72 [6, 14, 22, 30, 38, 45, 46, 47, 49, 51, 52, 53, 54, 55, 58, 64, 66, 69, 70, 72]
def split : Second.Split 6 := ⟨0,4,6,3,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x1000000001002000001000001002003004005000001002000000000000000001000001000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 73 schedule :=
  Lift.checked (k:=72) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 49, 51, 52, 53, 54, 55, 58, 64, 66, 69, 70, 72]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=72) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 49, 51, 52, 53, 54, 55, 58, 64, 66, 69, 70, 72]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 73 schedule 2370 (start 21) gridSmall73x15242 := runSmall73x15242

theorem grid : Lift.gate 73 22 21 frame split 15773
    (Carrier.stop 73 schedule gridSmall73x15242) = true := by decide +kernel

theorem entered : Lift.Entry rule 15773 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 15773 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=15773) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (15773+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=15773) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 15773 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small73x15242
