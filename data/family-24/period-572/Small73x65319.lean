import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall73x65319 73 0x1002000001002000000001002003000000001002003004005000000000001002003000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 33 "" 16384 10373
#last_grid gridSmall73x65319 runSmall73x65319

namespace Small73x65319
def rule := Lift.literal 72 [6, 14, 22, 30, 38, 46, 50, 51, 52, 58, 59, 63, 64, 67, 70, 71, 72]
def split : Second.Split 6 := ⟨2,0,3,1,4,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,31),.west⟩
def schedule := 0x1002000001002000000001002003000000001002003004005000000000001002003000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 73 schedule :=
  Lift.checked (k:=72) (rs:=[6, 14, 22, 30, 38, 46, 50, 51, 52, 58, 59, 63, 64, 67, 70, 71, 72]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=72) (rs:=[6, 14, 22, 30, 38, 46, 50, 51, 52, 58, 59, 63, 64, 67, 70, 71, 72]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 73 schedule 10373 (start 33) gridSmall73x65319 := runSmall73x65319

theorem grid : Lift.gate 73 15 33 frame split 65758
    (Carrier.stop 73 schedule gridSmall73x65319) = true := by decide +kernel

theorem entered : Lift.Entry rule 65758 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 65758 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=65758) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (65758+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=65758) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 65758 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small73x65319
