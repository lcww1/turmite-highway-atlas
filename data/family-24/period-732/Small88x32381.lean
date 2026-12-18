import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x32381 88 0x1000000001000000001002003000001000001002003004005006007000000001002000001000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 21 "" 16384 3959
#last_grid gridSmall88x32381 runSmall88x32381

namespace Small88x32381
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 60, 62, 65, 66, 74, 76, 80, 81, 83, 84, 86, 87]
def split : Second.Split 8 := ⟨0,4,6,5,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,19),.west⟩
def schedule := 0x1000000001000000001002003000001000001002003004005006007000000001002000001000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 60, 62, 65, 66, 74, 76, 80, 81, 83, 84, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 60, 62, 65, 66, 74, 76, 80, 81, 83, 84, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3959 (start 21) gridSmall88x32381 := runSmall88x32381

theorem grid : Lift.gate 88 15 21 frame split 33018
    (Carrier.stop 88 schedule gridSmall88x32381) = true := by decide +kernel

theorem entered : Lift.Entry rule 33018 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 33018 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=33018) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (33018+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=33018) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 33018 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x32381
