import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x51674 82 0x8000000000000001000000001002003000001000000000001000000001002000001000001002000000000000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 23 "" 16384 8959
#last_grid gridSmall82x51674 runSmall82x51674

namespace Small82x51674
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 52, 53, 54, 55, 58, 60, 63, 64, 66, 67, 68, 70, 74, 75, 77, 78, 79, 80]
def split : Second.Split 7 := ⟨3,3,4,1,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-13),.south⟩
def schedule := 0x8000000000000001000000001002003000001000000000001000000001002000001000001002000000000000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 53, 54, 55, 58, 60, 63, 64, 66, 67, 68, 70, 74, 75, 77, 78, 79, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 53, 54, 55, 58, 60, 63, 64, 66, 67, 68, 70, 74, 75, 77, 78, 79, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 8959 (start 23) gridSmall82x51674 := runSmall82x51674

theorem grid : Lift.gate 82 13 23 frame split 52155
    (Carrier.stop 82 schedule gridSmall82x51674) = true := by decide +kernel

theorem entered : Lift.Entry rule 52155 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 52155 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=52155) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (52155+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=52155) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 52155 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x51674
