import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x73871 72 0x1000001002003004000000001000000000000001002000000001002003004005000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 29 "" 16384 13570
#last_grid gridSmall72x73871 runSmall72x73871

namespace Small72x73871
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 48, 54, 55, 58, 59, 60, 61, 63, 64, 69, 71]
def split : Second.Split 6 := ⟨0,4,3,3,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-20),.south⟩
def schedule := 0x1000001002003004000000001000000000000001002000000001002003004005000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 54, 55, 58, 59, 60, 61, 63, 64, 69, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 54, 55, 58, 59, 60, 61, 63, 64, 69, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 13570 (start 29) gridSmall72x73871 := runSmall72x73871

theorem grid : Lift.gate 72 15 29 frame split 74297
    (Carrier.stop 72 schedule gridSmall72x73871) = true := by decide +kernel

theorem entered : Lift.Entry rule 74297 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 74297 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=74297) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (74297+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=74297) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 74297 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x73871
