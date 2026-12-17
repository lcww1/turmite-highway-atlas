import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x34175 82 0x8000001002003000001002003000000001000000000001002003004005000000000000001002000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 24 "" 16384 5161
#last_grid gridSmall82x34175 runSmall82x34175

namespace Small82x34175
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 55, 58, 59, 60, 61, 67, 68, 69, 71, 72, 76, 80]
def split : Second.Split 7 := ⟨2,4,2,2,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0x8000001002003000001002003000000001000000000001002003004005000000000000001002000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 58, 59, 60, 61, 67, 68, 69, 71, 72, 76, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 58, 59, 60, 61, 67, 68, 69, 71, 72, 76, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 5161 (start 24) gridSmall82x34175 := runSmall82x34175

theorem grid : Lift.gate 82 15 24 frame split 34651
    (Carrier.stop 82 schedule gridSmall82x34175) = true := by decide +kernel

theorem entered : Lift.Entry rule 34651 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 34651 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=34651) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (34651+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=34651) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 34651 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x34175
