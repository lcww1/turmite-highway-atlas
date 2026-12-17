import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x28687 82 0x8009000001002000001002000001002000000001002003000000000000001000001002003004000000001000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 22 "" 16384 3616
#last_grid gridSmall82x28687 runSmall82x28687

namespace Small82x28687
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 52, 54, 55, 60, 62, 63, 64, 65, 69, 70, 73, 76, 79]
def split : Second.Split 7 := ⟨3,5,4,1,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,-24),.south⟩
def schedule := 0x8009000001002000001002000001002000000001002003000000000000001000001002003004000000001000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 54, 55, 60, 62, 63, 64, 65, 69, 70, 73, 76, 79]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 54, 55, 60, 62, 63, 64, 65, 69, 70, 73, 76, 79]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 3616 (start 22) gridSmall82x28687 := runSmall82x28687

theorem grid : Lift.gate 82 13 22 frame split 29157
    (Carrier.stop 82 schedule gridSmall82x28687) = true := by decide +kernel

theorem entered : Lift.Entry rule 29157 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 29157 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=29157) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (29157+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=29157) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 29157 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x28687
