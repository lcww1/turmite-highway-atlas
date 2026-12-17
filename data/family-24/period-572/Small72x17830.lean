import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x17830 72 0x7008000001000001000001000001000000000000001002000000000000000001002000000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 16 "" 16384 3160
#last_grid gridSmall72x17830 runSmall72x17830

namespace Small72x17830
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 47, 48, 51, 52, 53, 54, 55, 58, 59, 60, 61, 63, 65, 67, 69]
def split : Second.Split 6 := ⟨0,4,0,3,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,17),.north⟩
def schedule := 0x7008000001000001000001000001000000000000001002000000000000000001002000000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 48, 51, 52, 53, 54, 55, 58, 59, 60, 61, 63, 65, 67, 69]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 48, 51, 52, 53, 54, 55, 58, 59, 60, 61, 63, 65, 67, 69]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 3160 (start 16) gridSmall72x17830 := runSmall72x17830

theorem grid : Lift.gate 72 13 16 frame split 18323
    (Carrier.stop 72 schedule gridSmall72x17830) = true := by decide +kernel

theorem entered : Lift.Entry rule 18323 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 18323 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=18323) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (18323+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=18323) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 18323 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x17830
