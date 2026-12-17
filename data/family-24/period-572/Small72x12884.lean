import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x12884 72 0x1000001002003000000000001002003004005006000000000001000001002003000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 20 "" 16384 1725
#last_grid gridSmall72x12884 runSmall72x12884

namespace Small72x12884
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 48, 52, 54, 55, 56, 63, 64, 65, 69, 71]
def split : Second.Split 6 := ⟨3,3,1,0,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,16),.north⟩
def schedule := 0x1000001002003000000000001002003004005006000000000001000001002003000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 52, 54, 55, 56, 63, 64, 65, 69, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 52, 54, 55, 56, 63, 64, 65, 69, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 1725 (start 20) gridSmall72x12884 := runSmall72x12884

theorem grid : Lift.gate 72 13 20 frame split 13325
    (Carrier.stop 72 schedule gridSmall72x12884) = true := by decide +kernel

theorem entered : Lift.Entry rule 13325 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 13325 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=13325) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (13325+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=13325) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 13325 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x12884
