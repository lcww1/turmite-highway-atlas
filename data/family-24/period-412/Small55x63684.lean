import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x63684 55 0x5000000001000000001002003004000001002000000000000001002003000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 34 "" 16384 13089
#last_grid gridSmall55x63684 runSmall55x63684

namespace Small55x63684
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 34, 38, 39, 40, 41, 44, 49, 50, 52, 53]
def split : Second.Split 4 := ⟨1,0,1,0,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-5),.south⟩
def schedule := 0x5000000001000000001002003004000001002000000000000001002003000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 34, 38, 39, 40, 41, 44, 49, 50, 52, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 34, 38, 39, 40, 41, 44, 49, 50, 52, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 13089 (start 34) gridSmall55x63684 := runSmall55x63684

theorem grid : Lift.gate 55 24 34 frame split 63995
    (Carrier.stop 55 schedule gridSmall55x63684) = true := by decide +kernel

theorem entered : Lift.Entry rule 63995 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 63995 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=63995) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (63995+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=63995) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 63995 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x63684
