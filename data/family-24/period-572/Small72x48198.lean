import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x48198 72 0x7008000001000000001002000001000001002003004005000001000000001002003004005000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 29 "" 16384 6582
#last_grid gridSmall72x48198 runSmall72x48198

namespace Small72x48198
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 52, 53, 55, 61, 63, 66, 67, 69]
def split : Second.Split 6 := ⟨0,1,2,3,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(4,25),.north⟩
def schedule := 0x7008000001000000001002000001000001002003004005000001000000001002003004005000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 52, 53, 55, 61, 63, 66, 67, 69]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 52, 53, 55, 61, 63, 66, 67, 69]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 6582 (start 29) gridSmall72x48198 := runSmall72x48198

theorem grid : Lift.gate 72 13 29 frame split 48671
    (Carrier.stop 72 schedule gridSmall72x48198) = true := by decide +kernel

theorem entered : Lift.Entry rule 48671 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 48671 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=48671) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (48671+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=48671) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 48671 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x48198
