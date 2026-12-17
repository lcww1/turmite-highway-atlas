import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x65453 72 0x1002003000001000000001002003004000001000001000000001002000000000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 27 "" 16384 10778
#last_grid gridSmall72x65453 runSmall72x65453

namespace Small72x65453
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 48, 49, 50, 53, 54, 56, 58, 63, 64, 66, 70, 71]
def split : Second.Split 6 := ⟨3,0,4,0,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-32),.south⟩
def schedule := 0x1002003000001000000001002003004000001000001000000001002000000000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 48, 49, 50, 53, 54, 56, 58, 63, 64, 66, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 48, 49, 50, 53, 54, 56, 58, 63, 64, 66, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 10778 (start 27) gridSmall72x65453 := runSmall72x65453

theorem grid : Lift.gate 72 13 27 frame split 65925
    (Carrier.stop 72 schedule gridSmall72x65453) = true := by decide +kernel

theorem entered : Lift.Entry rule 65925 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 65925 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=65925) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (65925+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=65925) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 65925 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x65453
