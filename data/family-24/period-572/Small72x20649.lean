import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x20649 72 0x7008000001002003004005000000000000000000001000000001000001000001002003004005000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 22 "" 16384 2906
#last_grid gridSmall72x20649 runSmall72x20649

namespace Small72x20649
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 51, 53, 55, 56, 58, 59, 60, 61, 62, 63, 69]
def split : Second.Split 6 := ⟨2,3,6,1,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-15),.east⟩
def schedule := 0x7008000001002003004005000000000000000000001000000001000001000001002003004005000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 51, 53, 55, 56, 58, 59, 60, 61, 62, 63, 69]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 51, 53, 55, 56, 58, 59, 60, 61, 62, 63, 69]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 2906 (start 22) gridSmall72x20649 := runSmall72x20649

theorem grid : Lift.gate 72 14 22 frame split 21098
    (Carrier.stop 72 schedule gridSmall72x20649) = true := by decide +kernel

theorem entered : Lift.Entry rule 21098 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 21098 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=21098) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (21098+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=21098) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 21098 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x20649
