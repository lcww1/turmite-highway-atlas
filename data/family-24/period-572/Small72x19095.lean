import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x19095 72 0x1000000000001002000001002003000000001002003000001002000001000000000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 15 "" 16384 2668
#last_grid gridSmall72x19095 runSmall72x19095

namespace Small72x19095
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 48, 49, 50, 52, 55, 59, 60, 64, 67, 68, 69, 71]
def split : Second.Split 6 := ⟨1,3,6,2,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,24),.west⟩
def schedule := 0x1000000000001002000001002003000000001002003000001002000001000000000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 48, 49, 50, 52, 55, 59, 60, 64, 67, 68, 69, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 48, 49, 50, 52, 55, 59, 60, 64, 67, 68, 69, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 2668 (start 15) gridSmall72x19095 := runSmall72x19095

theorem grid : Lift.gate 72 14 15 frame split 19520
    (Carrier.stop 72 schedule gridSmall72x19095) = true := by decide +kernel

theorem entered : Lift.Entry rule 19520 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 19520 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=19520) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (19520+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=19520) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 19520 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x19095
