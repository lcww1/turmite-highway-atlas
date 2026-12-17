import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x23691 72 0x1000001000001002000001002003004000000000001002003004005000001000000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 23 "" 16384 3566
#last_grid gridSmall72x23691 runSmall72x23691

namespace Small72x23691
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 48, 49, 51, 57, 58, 59, 64, 67, 69, 71]
def split : Second.Split 6 := ⟨2,3,2,1,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-4),.west⟩
def schedule := 0x1000001000001002000001002003004000000000001002003004005000001000000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 49, 51, 57, 58, 59, 64, 67, 69, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 49, 51, 57, 58, 59, 64, 67, 69, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 3566 (start 23) gridSmall72x23691 := runSmall72x23691

theorem grid : Lift.gate 72 31 23 frame split 24108
    (Carrier.stop 72 schedule gridSmall72x23691) = true := by decide +kernel

theorem entered : Lift.Entry rule 24108 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 24108 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=24108) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (24108+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=24108) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 24108 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x23691
