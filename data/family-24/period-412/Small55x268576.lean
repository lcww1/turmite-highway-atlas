import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x268576 55 0x1002000000000000001000000001002000000000000001000001000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 45 "" 16384 70750
#last_grid gridSmall55x268576 runSmall55x268576

namespace Small55x268576
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 35, 37, 39, 40, 41, 42, 45, 46, 48, 49, 50, 51, 54]
def split : Second.Split 4 := ⟨1,2,4,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-29,-40),.south⟩
def schedule := 0x1002000000000000001000000001002000000000000001000001000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 35, 37, 39, 40, 41, 42, 45, 46, 48, 49, 50, 51, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 35, 37, 39, 40, 41, 42, 45, 46, 48, 49, 50, 51, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 70750 (start 45) gridSmall55x268576 := runSmall55x268576

theorem grid : Lift.gate 55 22 45 frame split 268885
    (Carrier.stop 55 schedule gridSmall55x268576) = true := by decide +kernel

theorem entered : Lift.Entry rule 268885 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 268885 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=268885) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (268885+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=268885) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 268885 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x268576
