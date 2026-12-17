import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x60617 72 0x1002000001002003004000001002003004005006007008000001002000001000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 36 "" 16384 8435
#last_grid gridSmall72x60617 runSmall72x60617

namespace Small72x60617
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 47, 49, 52, 61, 66, 69, 70, 71]
def split : Second.Split 6 := ⟨0,4,1,3,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-31,-11),.west⟩
def schedule := 0x1002000001002003004000001002003004005006007008000001002000001000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 49, 52, 61, 66, 69, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 49, 52, 61, 66, 69, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 8435 (start 36) gridSmall72x60617 := runSmall72x60617

theorem grid : Lift.gate 72 45 36 frame split 61110
    (Carrier.stop 72 schedule gridSmall72x60617) = true := by decide +kernel

theorem entered : Lift.Entry rule 61110 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 61110 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=61110) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (61110+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=61110) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 61110 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x60617
