import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x38542 88 0x100200300000000000000000000000000100200300400000100000100000100000000100200300000000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 21 "" 16384 4839
#last_grid gridSmall88x38542 runSmall88x38542

namespace Small88x38542
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 59, 60, 64, 65, 67, 69, 71, 76, 77, 78, 79, 80, 81, 82, 83, 87]
def split : Second.Split 8 := ⟨0,3,3,5,3,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-17),.south⟩
def schedule := 0x100200300000000000000000000000000100200300400000100000100000100000000100200300000000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 60, 64, 65, 67, 69, 71, 76, 77, 78, 79, 80, 81, 82, 83, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 60, 64, 65, 67, 69, 71, 76, 77, 78, 79, 80, 81, 82, 83, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 4839 (start 21) gridSmall88x38542 := runSmall88x38542

theorem grid : Lift.gate 88 21 21 frame split 39463
    (Carrier.stop 88 schedule gridSmall88x38542) = true := by decide +kernel

theorem entered : Lift.Entry rule 39463 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 39463 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=39463) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (39463+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=39463) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 39463 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x38542
