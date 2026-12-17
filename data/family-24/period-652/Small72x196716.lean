import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x196716 72 0x1002000000001000001000000001000001002000000001000000001000001000000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 43 "" 16384 41659
#last_grid gridSmall72x196716 runSmall72x196716

namespace Small72x196716
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 47, 48, 50, 52, 53, 55, 56, 59, 61, 62, 64, 66, 67, 70, 71]
def split : Second.Split 6 := ⟨1,4,3,2,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,49),.west⟩
def schedule := 0x1002000000001000001000000001000001002000000001000000001000001000000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 48, 50, 52, 53, 55, 56, 59, 61, 62, 64, 66, 67, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 48, 50, 52, 53, 55, 56, 59, 61, 62, 64, 66, 67, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 41659 (start 43) gridSmall72x196716 := runSmall72x196716

theorem grid : Lift.gate 72 15 43 frame split 197150
    (Carrier.stop 72 schedule gridSmall72x196716) = true := by decide +kernel

theorem entered : Lift.Entry rule 197150 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 197150 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=197150) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (197150+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=197150) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 197150 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x196716
