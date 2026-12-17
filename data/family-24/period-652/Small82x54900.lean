import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x54900 82 0x800000000100200300000100200300000100000000000100200000100200300000100000000100200000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 35 "" 16384 7017
#last_grid gridSmall82x54900 runSmall82x54900

namespace Small82x54900
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 54, 57, 58, 60, 64, 67, 68, 69, 71, 75, 79, 80]
def split : Second.Split 7 := ⟨4,3,4,0,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-28,-29),.south⟩
def schedule := 0x800000000100200300000100200300000100000000000100200000100200300000100000000100200000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 54, 57, 58, 60, 64, 67, 68, 69, 71, 75, 79, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 54, 57, 58, 60, 64, 67, 68, 69, 71, 75, 79, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 7017 (start 35) gridSmall82x54900 := runSmall82x54900

theorem grid : Lift.gate 82 13 35 frame split 55395
    (Carrier.stop 82 schedule gridSmall82x54900) = true := by decide +kernel

theorem entered : Lift.Entry rule 55395 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 55395 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=55395) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (55395+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=55395) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 55395 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x54900
