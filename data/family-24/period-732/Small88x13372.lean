import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x13372 88 0x1002003000000000000000000001000001000000000000001002003004005000000001002000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1792
#last_grid gridSmall88x13372 runSmall88x13372

namespace Small88x13372
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 60, 63, 64, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 86, 87]
def split : Second.Split 8 := ⟨4,5,4,1,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0x1002003000000000000000000001000001000000000000001002003004005000000001002000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 63, 64, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 63, 64, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 82, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 1792 (start 11) gridSmall88x13372 := runSmall88x13372

theorem grid : Lift.gate 88 13 11 frame split 13905
    (Carrier.stop 88 schedule gridSmall88x13372) = true := by decide +kernel

theorem entered : Lift.Entry rule 13905 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 13905 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=13905) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (13905+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=13905) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 13905 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x13372
