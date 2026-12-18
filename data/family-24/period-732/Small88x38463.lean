import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x38463 88 0x900a00b000001002000000000000000000001002000000001002003004000001002003004000001000000001000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 25 "" 16384 4509
#last_grid gridSmall88x38463 runSmall88x38463

namespace Small88x38463
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 59, 60, 62, 67, 72, 73, 76, 77, 78, 79, 80, 81, 84]
def split : Second.Split 8 := ⟨3,5,5,2,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-22),.east⟩
def schedule := 0x900a00b000001002000000000000000000001002000000001002003004000001002003004000001000000001000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 59, 60, 62, 67, 72, 73, 76, 77, 78, 79, 80, 81, 84]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 59, 60, 62, 67, 72, 73, 76, 77, 78, 79, 80, 81, 84]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 4509 (start 25) gridSmall88x38463 := runSmall88x38463

theorem grid : Lift.gate 88 15 25 frame split 39040
    (Carrier.stop 88 schedule gridSmall88x38463) = true := by decide +kernel

theorem entered : Lift.Entry rule 39040 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 39040 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=39040) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (39040+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=39040) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 39040 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x38463
