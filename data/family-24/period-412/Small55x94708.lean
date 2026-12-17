import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x94708 55 0x5000000000001000001000000000000000001000000000000001000001002000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 42 "" 16384 25294
#last_grid gridSmall55x94708 runSmall55x94708

namespace Small55x94708
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 36, 38, 39, 40, 41, 43, 44, 45, 46, 47, 49, 51, 52, 53]
def split : Second.Split 4 := ⟨1,2,1,0,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,-28),.south⟩
def schedule := 0x5000000000001000001000000000000000001000000000000001000001002000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 36, 38, 39, 40, 41, 43, 44, 45, 46, 47, 49, 51, 52, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 36, 38, 39, 40, 41, 43, 44, 45, 46, 47, 49, 51, 52, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 25294 (start 42) gridSmall55x94708 := runSmall55x94708

theorem grid : Lift.gate 55 15 42 frame split 95005
    (Carrier.stop 55 schedule gridSmall55x94708) = true := by decide +kernel

theorem entered : Lift.Entry rule 95005 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 95005 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=95005) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (95005+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=95005) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 95005 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x94708
