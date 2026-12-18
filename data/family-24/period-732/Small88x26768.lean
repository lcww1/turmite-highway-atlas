import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x26768 88 0x9000000000000001000000000000001000001002000001000000001002000000001002003000000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 18 "" 16384 4337
#last_grid gridSmall88x26768 runSmall88x26768

namespace Small88x26768
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 66, 67, 70, 71, 73, 76, 78, 79, 80, 81, 83, 84, 85, 86]
def split : Second.Split 8 := ⟨0,2,4,5,4,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0x9000000000000001000000000000001000001002000001000000001002000000001002003000000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 66, 67, 70, 71, 73, 76, 78, 79, 80, 81, 83, 84, 85, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 66, 67, 70, 71, 73, 76, 78, 79, 80, 81, 83, 84, 85, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 4337 (start 18) gridSmall88x26768 := runSmall88x26768

theorem grid : Lift.gate 88 14 18 frame split 27379
    (Carrier.stop 88 schedule gridSmall88x26768) = true := by decide +kernel

theorem entered : Lift.Entry rule 27379 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 27379 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=27379) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (27379+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=27379) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 27379 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x26768
