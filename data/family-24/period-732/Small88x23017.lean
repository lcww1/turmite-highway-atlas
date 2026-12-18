import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x23017 88 0x100200000100200300000000100000100000100200300000000100000100200300400000100000000100200300400500600700800900a00b000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 20 "" 16384 2611
#last_grid gridSmall88x23017 runSmall88x23017

namespace Small88x23017
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 60, 61, 63, 68, 70, 71, 75, 77, 79, 80, 84, 87]
def split : Second.Split 8 := ⟨4,4,2,1,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0x100200000100200300000000100000100000100200300000000100000100200300400000100000000100200300400500600700800900a00b000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 60, 61, 63, 68, 70, 71, 75, 77, 79, 80, 84, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 60, 61, 63, 68, 70, 71, 75, 77, 79, 80, 84, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2611 (start 20) gridSmall88x23017 := runSmall88x23017

theorem grid : Lift.gate 88 13 20 frame split 23571
    (Carrier.stop 88 schedule gridSmall88x23017) = true := by decide +kernel

theorem entered : Lift.Entry rule 23571 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 23571 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=23571) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (23571+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=23571) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 23571 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x23017
