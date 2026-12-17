import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x19016 72 0x1000000000001000000000001000000001000001002003004005006007000001002003000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 12 "" 16384 2656
#last_grid gridSmall72x19016 runSmall72x19016

namespace Small72x19016
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 50, 58, 60, 61, 63, 64, 65, 67, 68, 69, 71]
def split : Second.Split 6 := ⟨1,0,6,2,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-11),.east⟩
def schedule := 0x1000000000001000000000001000000001000001002003004005006007000001002003000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 50, 58, 60, 61, 63, 64, 65, 67, 68, 69, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 50, 58, 60, 61, 63, 64, 65, 67, 68, 69, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 2656 (start 12) gridSmall72x19016 := runSmall72x19016

theorem grid : Lift.gate 72 19 12 frame split 19706
    (Carrier.stop 72 schedule gridSmall72x19016) = true := by decide +kernel

theorem entered : Lift.Entry rule 19706 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 19706 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=19706) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (19706+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=19706) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 19706 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x19016
