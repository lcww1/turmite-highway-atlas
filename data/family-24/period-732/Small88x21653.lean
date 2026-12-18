import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x21653 88 0x900a000001000000000000000001000001000000001000000000000001000000001002000000001002003000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 18 "" 16384 2793
#last_grid gridSmall88x21653 runSmall88x21653

namespace Small88x21653
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 62, 63, 66, 67, 69, 70, 71, 72, 74, 75, 77, 79, 80, 81, 82, 83, 85]
def split : Second.Split 8 := ⟨0,1,7,5,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,19),.west⟩
def schedule := 0x900a000001000000000000000001000001000000001000000000000001000000001002000000001002003000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 62, 63, 66, 67, 69, 70, 71, 72, 74, 75, 77, 79, 80, 81, 82, 83, 85]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 62, 63, 66, 67, 69, 70, 71, 72, 74, 75, 77, 79, 80, 81, 82, 83, 85]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2793 (start 18) gridSmall88x21653 := runSmall88x21653

theorem grid : Lift.gate 88 15 18 frame split 22290
    (Carrier.stop 88 schedule gridSmall88x21653) = true := by decide +kernel

theorem entered : Lift.Entry rule 22290 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 22290 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=22290) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (22290+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=22290) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 22290 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x21653
