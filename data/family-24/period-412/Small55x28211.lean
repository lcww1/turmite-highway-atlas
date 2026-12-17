import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x28211 55 0x1000001002003004000001002000001000000000001002003000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 26 "" 16384 5497
#last_grid gridSmall55x28211 runSmall55x28211

namespace Small55x28211
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 34, 38, 39, 40, 42, 45, 50, 52, 53, 54]
def split : Second.Split 4 := ⟨0,0,1,1,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(3,29),.west⟩
def schedule := 0x1000001002003004000001002000001000000000001002003000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 38, 39, 40, 42, 45, 50, 52, 53, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 38, 39, 40, 42, 45, 50, 52, 53, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 5497 (start 26) gridSmall55x28211 := runSmall55x28211

theorem grid : Lift.gate 55 15 26 frame split 28322
    (Carrier.stop 55 schedule gridSmall55x28211) = true := by decide +kernel

theorem entered : Lift.Entry rule 28322 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 28322 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=28322) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (28322+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=28322) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 28322 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x28211
