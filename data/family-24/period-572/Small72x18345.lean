import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x18345 72 0x7000000000001000000001002003004000000001000001000000001002000001002000001002000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 18 "" 16384 2704
#last_grid gridSmall72x18345 runSmall72x18345

namespace Small72x18345
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 48, 51, 54, 55, 57, 59, 60, 65, 66, 68, 69, 70]
def split : Second.Split 6 := ⟨3,0,0,0,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,19),.north⟩
def schedule := 0x7000000000001000000001002003004000000001000001000000001002000001002000001002000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 48, 51, 54, 55, 57, 59, 60, 65, 66, 68, 69, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 48, 51, 54, 55, 57, 59, 60, 65, 66, 68, 69, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 2704 (start 18) gridSmall72x18345 := runSmall72x18345

theorem grid : Lift.gate 72 13 18 frame split 18791
    (Carrier.stop 72 schedule gridSmall72x18345) = true := by decide +kernel

theorem entered : Lift.Entry rule 18791 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 18791 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=18791) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (18791+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=18791) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 18791 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x18345
