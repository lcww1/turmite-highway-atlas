import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x22864 88 0x900a000000001002003004000000001002000001002000001002003000000001002000000000001002000000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 24 "" 16384 2690
#last_grid gridSmall88x22864 runSmall88x22864

namespace Small88x22864
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 58, 59, 62, 63, 64, 67, 68, 72, 75, 78, 79, 84, 85]
def split : Second.Split 8 := ⟨1,2,2,4,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-14),.south⟩
def schedule := 0x900a000000001002003004000000001002000001002000001002003000000001002000000000001002000000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 59, 62, 63, 64, 67, 68, 72, 75, 78, 79, 84, 85]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 59, 62, 63, 64, 67, 68, 72, 75, 78, 79, 84, 85]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2690 (start 24) gridSmall88x22864 := runSmall88x22864

theorem grid : Lift.gate 88 13 24 frame split 23461
    (Carrier.stop 88 schedule gridSmall88x22864) = true := by decide +kernel

theorem entered : Lift.Entry rule 23461 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 23461 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=23461) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (23461+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=23461) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 23461 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x22864
