import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x18448 64 0x1002003004005000001002003004005000001000000000001000000001002000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 23 "" 16384 3113
#last_grid gridSmall64x18448 runSmall64x18448

namespace Small64x18448
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 40, 41, 44, 45, 47, 48, 49, 51, 57, 63]
def split : Second.Split 5 := ⟨2,3,3,0,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-3),.south⟩
def schedule := 0x1002003004005000001002003004005000001000000000001000000001002000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 41, 44, 45, 47, 48, 49, 51, 57, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 41, 44, 45, 47, 48, 49, 51, 57, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 3113 (start 23) gridSmall64x18448 := runSmall64x18448

theorem grid : Lift.gate 64 25 23 frame split 18903
    (Carrier.stop 64 schedule gridSmall64x18448) = true := by decide +kernel

theorem entered : Lift.Entry rule 18903 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 18903 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=18903) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (18903+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=18903) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 18903 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x18448
