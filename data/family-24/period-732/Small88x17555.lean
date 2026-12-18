import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x17555 88 0x9000000001000001002000001000001000000000000001002003004000000001002003004005000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 16 "" 16384 2200
#last_grid gridSmall88x17555 runSmall88x17555

namespace Small88x17555
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 61, 67, 68, 73, 74, 75, 76, 78, 80, 83, 85, 86]
def split : Second.Split 8 := ⟨3,4,4,2,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0x9000000001000001002000001000001000000000000001002003004000000001002003004005000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 67, 68, 73, 74, 75, 76, 78, 80, 83, 85, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 67, 68, 73, 74, 75, 76, 78, 80, 83, 85, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2200 (start 16) gridSmall88x17555 := runSmall88x17555

theorem grid : Lift.gate 88 14 16 frame split 18093
    (Carrier.stop 88 schedule gridSmall88x17555) = true := by decide +kernel

theorem entered : Lift.Entry rule 18093 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 18093 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=18093) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (18093+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=18093) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 18093 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x17555
