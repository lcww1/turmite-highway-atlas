import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x55271 64 0x1000000000000000000000001002003004000001002003004000001000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 38 "" 16384 9905
#last_grid gridSmall64x55271 runSmall64x55271

namespace Small64x55271
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 42, 43, 45, 50, 55, 56, 57, 58, 59, 60, 61, 63]
def split : Second.Split 5 := ⟨0,2,2,2,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,-20),.east⟩
def schedule := 0x1000000000000000000000001002003004000001002003004000001000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 45, 50, 55, 56, 57, 58, 59, 60, 61, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 45, 50, 55, 56, 57, 58, 59, 60, 61, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 9905 (start 38) gridSmall64x55271 := runSmall64x55271

theorem grid : Lift.gate 64 23 38 frame split 55692
    (Carrier.stop 64 schedule gridSmall64x55271) = true := by decide +kernel

theorem entered : Lift.Entry rule 55692 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 55692 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=55692) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (55692+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=55692) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 55692 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x55271
