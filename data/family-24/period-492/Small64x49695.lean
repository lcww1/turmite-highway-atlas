import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x49695 64 0x6007000000001000000000001000001000000001000001000001002003000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 60 "" 16384 8547
#last_grid gridSmall64x49695 runSmall64x49695

namespace Small64x49695
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 42, 43, 47, 49, 51, 52, 54, 56, 57, 58, 60, 61]
def split : Second.Split 5 := ⟨0,0,5,2,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,-6),.east⟩
def schedule := 0x6007000000001000000000001000001000000001000001000001002003000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 47, 49, 51, 52, 54, 56, 57, 58, 60, 61]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 47, 49, 51, 52, 54, 56, 57, 58, 60, 61]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 8547 (start 60) gridSmall64x49695 := runSmall64x49695

theorem grid : Lift.gate 64 27 60 frame split 50116
    (Carrier.stop 64 schedule gridSmall64x49695) = true := by decide +kernel

theorem entered : Lift.Entry rule 50116 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 50116 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=50116) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (50116+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=50116) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 50116 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x49695
