import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x20359 72 0x1002000001000001002003004000001002003004005006000000000000000001002000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 21 "" 16384 3023
#last_grid gridSmall72x20359 runSmall72x20359

namespace Small72x20359
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 49, 50, 51, 52, 53, 60, 65, 67, 70, 71]
def split : Second.Split 6 := ⟨2,0,1,1,4,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-18),.east⟩
def schedule := 0x1002000001000001002003004000001002003004005006000000000000000001002000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 49, 50, 51, 52, 53, 60, 65, 67, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 49, 50, 51, 52, 53, 60, 65, 67, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 3023 (start 21) gridSmall72x20359 := runSmall72x20359

theorem grid : Lift.gate 72 15 21 frame split 20548
    (Carrier.stop 72 schedule gridSmall72x20359) = true := by decide +kernel

theorem entered : Lift.Entry rule 20548 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 20548 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=20548) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (20548+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=20548) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 20548 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x20359
