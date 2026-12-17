import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x18984 72 0x7000000001002000001002003004000001000001002003004005000000000001002003004000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 25 "" 16384 2426
#last_grid gridSmall72x18984 runSmall72x18984

namespace Small72x18984
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 51, 52, 53, 59, 61, 66, 69, 70]
def split : Second.Split 6 := ⟨0,1,1,3,3,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-14),.south⟩
def schedule := 0x7000000001002000001002003004000001000001002003004005000000000001002003004000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 51, 52, 53, 59, 61, 66, 69, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 51, 52, 53, 59, 61, 66, 69, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 2426 (start 25) gridSmall72x18984 := runSmall72x18984

theorem grid : Lift.gate 72 13 25 frame split 19477
    (Carrier.stop 72 schedule gridSmall72x18984) = true := by decide +kernel

theorem entered : Lift.Entry rule 19477 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 19477 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=19477) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (19477+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=19477) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 19477 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x18984
