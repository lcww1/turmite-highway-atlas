import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x56475 64 0x6007000001002000001002000000000001002000001002003004005006007000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 25 "" 16384 8404
#last_grid gridSmall64x56475 runSmall64x56475

namespace Small64x56475
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 41, 42, 50, 53, 54, 55, 58, 61]
def split : Second.Split 5 := ⟨1,3,4,1,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-20,-2),.west⟩
def schedule := 0x6007000001002000001002000000000001002000001002003004005006007000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 41, 42, 50, 53, 54, 55, 58, 61]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 41, 42, 50, 53, 54, 55, 58, 61]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 8404 (start 25) gridSmall64x56475 := runSmall64x56475

theorem grid : Lift.gate 64 40 25 frame split 56852
    (Carrier.stop 64 schedule gridSmall64x56475) = true := by decide +kernel

theorem entered : Lift.Entry rule 56852 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 56852 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=56852) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (56852+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=56852) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 56852 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x56475
