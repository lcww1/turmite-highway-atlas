import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x140276 72 0x1002000000000001002000001002000001002003004000000001002003000000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 49 "" 16384 24293
#last_grid gridSmall72x140276 runSmall72x140276

namespace Small72x140276
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 48, 49, 53, 54, 59, 62, 65, 66, 67, 70, 71]
def split : Second.Split 6 := ⟨3,2,2,0,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-29,28),.north⟩
def schedule := 0x1002000000000001002000001002000001002003004000000001002003000000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 48, 49, 53, 54, 59, 62, 65, 66, 67, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 48, 49, 53, 54, 59, 62, 65, 66, 67, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 24293 (start 49) gridSmall72x140276 := runSmall72x140276

theorem grid : Lift.gate 72 18 49 frame split 140693
    (Carrier.stop 72 schedule gridSmall72x140276) = true := by decide +kernel

theorem entered : Lift.Entry rule 140693 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 140693 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=140693) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (140693+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=140693) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 140693 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x140276
