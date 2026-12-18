import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x30463 88 0x900a00000000000100000000100200000100000100000100000100200000100000100000100200300000000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 24 "" 16384 3596
#last_grid gridSmall88x30463 runSmall88x30463

namespace Small88x30463
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 59, 60, 64, 66, 68, 71, 73, 75, 77, 80, 81, 83, 84, 85]
def split : Second.Split 8 := ⟨4,6,3,1,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-6),.south⟩
def schedule := 0x900a00000000000100000000100200000100000100000100000100200000100000100000100200300000000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 60, 64, 66, 68, 71, 73, 75, 77, 80, 81, 83, 84, 85]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 60, 64, 66, 68, 71, 73, 75, 77, 80, 81, 83, 84, 85]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3596 (start 24) gridSmall88x30463 := runSmall88x30463

theorem grid : Lift.gate 88 21 24 frame split 31025
    (Carrier.stop 88 schedule gridSmall88x30463) = true := by decide +kernel

theorem entered : Lift.Entry rule 31025 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 31025 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=31025) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (31025+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=31025) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 31025 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x30463
