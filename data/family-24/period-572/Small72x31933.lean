import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x31933 72 0x1000000000000000000001000000000001000000001002000000000000000000001002000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 27 "" 16384 5594
#last_grid gridSmall72x31933 runSmall72x31933

namespace Small72x31933
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 49, 50, 51, 52, 53, 54, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71]
def split : Second.Split 6 := ⟨2,2,6,1,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,9),.north⟩
def schedule := 0x1000000000000000000001000000000001000000001002000000000000000000001002000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 49, 50, 51, 52, 53, 54, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 49, 50, 51, 52, 53, 54, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 5594 (start 27) gridSmall72x31933 := runSmall72x31933

theorem grid : Lift.gate 72 20 27 frame split 32363
    (Carrier.stop 72 schedule gridSmall72x31933) = true := by decide +kernel

theorem entered : Lift.Entry rule 32363 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 32363 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=32363) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (32363+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=32363) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 32363 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x31933
