import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x22171 64 0x1000001000000001000001000000001000000000001000000000001000001002000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 20 "" 16384 3947
#last_grid gridSmall64x22171 runSmall64x22171

namespace Small64x22171
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 40, 43, 45, 46, 47, 49, 50, 51, 53, 54, 56, 58, 59, 61, 63]
def split : Second.Split 5 := ⟨0,0,1,2,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-18),.east⟩
def schedule := 0x1000001000000001000001000000001000000000001000000000001000001002000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 43, 45, 46, 47, 49, 50, 51, 53, 54, 56, 58, 59, 61, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 43, 45, 46, 47, 49, 50, 51, 53, 54, 56, 58, 59, 61, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 3947 (start 20) gridSmall64x22171 := runSmall64x22171

theorem grid : Lift.gate 64 15 20 frame split 22796
    (Carrier.stop 64 schedule gridSmall64x22171) = true := by decide +kernel

theorem entered : Lift.Entry rule 22796 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 22796 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=22796) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (22796+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=22796) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 22796 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x22171
