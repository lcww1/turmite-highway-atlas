import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x340668 55 0x1000001000000001002000000001002000000001002000000001002000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 50 "" 16384 85698
#last_grid gridSmall55x340668 runSmall55x340668

namespace Small55x340668
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 34, 37, 38, 41, 42, 45, 46, 49, 50, 52, 54]
def split : Second.Split 4 := ⟨1,0,4,0,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-54),.south⟩
def schedule := 0x1000001000000001002000000001002000000001002000000001002000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 37, 38, 41, 42, 45, 46, 49, 50, 52, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 37, 38, 41, 42, 45, 46, 49, 50, 52, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 85698 (start 50) gridSmall55x340668 := runSmall55x340668

theorem grid : Lift.gate 55 23 50 frame split 340993
    (Carrier.stop 55 schedule gridSmall55x340668) = true := by decide +kernel

theorem entered : Lift.Entry rule 340993 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 340993 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=340993) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (340993+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=340993) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 340993 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x340668
