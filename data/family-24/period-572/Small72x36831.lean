import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x36831 72 0x1002000000000000000000001000000001000001002003000001002000001002000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 24 "" 16384 5886
#last_grid gridSmall72x36831 runSmall72x36831

namespace Small72x36831
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 47, 50, 53, 57, 59, 60, 62, 63, 64, 65, 66, 67, 70, 71]
def split : Second.Split 6 := ⟨2,2,5,1,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-4),.west⟩
def schedule := 0x1002000000000000000000001000000001000001002003000001002000001002000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 50, 53, 57, 59, 60, 62, 63, 64, 65, 66, 67, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 50, 53, 57, 59, 60, 62, 63, 64, 65, 66, 67, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 5886 (start 24) gridSmall72x36831 := runSmall72x36831

theorem grid : Lift.gate 72 33 24 frame split 37256
    (Carrier.stop 72 schedule gridSmall72x36831) = true := by decide +kernel

theorem entered : Lift.Entry rule 37256 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 37256 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=37256) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (37256+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=37256) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 37256 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x36831
