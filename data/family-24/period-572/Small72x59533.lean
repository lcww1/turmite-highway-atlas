import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x59533 72 0x1000000000001002003000000001002000000001000001000001000001002000000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 24 "" 16384 11112
#last_grid gridSmall72x59533 runSmall72x59533

namespace Small72x59533
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 47, 48, 51, 53, 55, 57, 58, 61, 62, 66, 67, 68, 70, 71]
def split : Second.Split 6 := ⟨0,1,6,3,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(29,-17),.east⟩
def schedule := 0x1000000000001002003000000001002000000001000001000001000001002000000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 48, 51, 53, 55, 57, 58, 61, 62, 66, 67, 68, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 48, 51, 53, 55, 57, 58, 61, 62, 66, 67, 68, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 11112 (start 24) gridSmall72x59533 := runSmall72x59533

theorem grid : Lift.gate 72 18 24 frame split 60026
    (Carrier.stop 72 schedule gridSmall72x59533) = true := by decide +kernel

theorem entered : Lift.Entry rule 60026 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 60026 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=60026) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (60026+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=60026) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 60026 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x59533
