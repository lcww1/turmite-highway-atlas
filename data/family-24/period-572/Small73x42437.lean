import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall73x42437 73 0x7000001000000000000001000001002000001002000000001002000001000000000000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 33 "" 16384 6806
#last_grid gridSmall73x42437 runSmall73x42437

namespace Small73x42437
def rule := Lift.literal 72 [6, 14, 22, 30, 38, 45, 47, 49, 50, 51, 52, 54, 57, 58, 61, 64, 66, 67, 68, 69, 71]
def split : Second.Split 6 := ⟨0,0,0,3,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,-17),.east⟩
def schedule := 0x7000001000000000000001000001002000001002000000001002000001000000000000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 73 schedule :=
  Lift.checked (k:=72) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 50, 51, 52, 54, 57, 58, 61, 64, 66, 67, 68, 69, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=72) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 50, 51, 52, 54, 57, 58, 61, 64, 66, 67, 68, 69, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 73 schedule 6806 (start 33) gridSmall73x42437 := runSmall73x42437

theorem grid : Lift.gate 73 15 33 frame split 42930
    (Carrier.stop 73 schedule gridSmall73x42437) = true := by decide +kernel

theorem entered : Lift.Entry rule 42930 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 42930 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=42930) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (42930+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=42930) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 42930 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small73x42437
