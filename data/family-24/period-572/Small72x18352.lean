import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x18352 72 0x1000000001002003004000000000000001000000000000000000000001002000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 21 "" 16384 3129
#last_grid gridSmall72x18352 runSmall72x18352

namespace Small72x18352
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 65, 66, 68, 69, 70, 71]
def split : Second.Split 6 := ⟨1,4,0,2,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-13),.south⟩
def schedule := 0x1000000001002003004000000000000001000000000000000000000001002000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 65, 66, 68, 69, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 65, 66, 68, 69, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 3129 (start 21) gridSmall72x18352 := runSmall72x18352

theorem grid : Lift.gate 72 13 21 frame split 18767
    (Carrier.stop 72 schedule gridSmall72x18352) = true := by decide +kernel

theorem entered : Lift.Entry rule 18767 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 18767 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=18767) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (18767+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=18767) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 18767 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x18352
