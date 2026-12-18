import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x13946 88 0x1002003000001002000001002003000001002003000000001000000001002000000000001000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1597
#last_grid gridSmall88x13946 runSmall88x13946

namespace Small88x13946
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 64, 65, 68, 69, 71, 72, 76, 80, 83, 87]
def split : Second.Split 8 := ⟨3,4,8,2,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1002003000001002000001002003000001002003000000001000000001002000000000001000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 64, 65, 68, 69, 71, 72, 76, 80, 83, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 64, 65, 68, 69, 71, 72, 76, 80, 83, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 1597 (start 11) gridSmall88x13946 := runSmall88x13946

theorem grid : Lift.gate 88 14 11 frame split 14483
    (Carrier.stop 88 schedule gridSmall88x13946) = true := by decide +kernel

theorem entered : Lift.Entry rule 14483 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 14483 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=14483) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (14483+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=14483) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 14483 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x13946
