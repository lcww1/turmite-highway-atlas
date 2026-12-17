import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x22576 64 0x6007008000001002000000001000000000001002000000000000000000000001000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 24 "" 16384 4421
#last_grid gridSmall64x22576 runSmall64x22576

namespace Small64x22576
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 52, 53, 54, 56, 57, 60]
def split : Second.Split 5 := ⟨0,2,5,2,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,16),.north⟩
def schedule := 0x6007008000001002000000001000000000001002000000000000000000000001000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 52, 53, 54, 56, 57, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 52, 53, 54, 56, 57, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 4421 (start 24) gridSmall64x22576 := runSmall64x22576

theorem grid : Lift.gate 64 13 24 frame split 22949
    (Carrier.stop 64 schedule gridSmall64x22576) = true := by decide +kernel

theorem entered : Lift.Entry rule 22949 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 22949 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=22949) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (22949+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=22949) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 22949 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x22576
