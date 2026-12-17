import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x13693 64 0x6000000001000000000001002000000000001002000000000000000000001000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 15 "" 16384 2472
#last_grid gridSmall64x13693 runSmall64x13693

namespace Small64x13693
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 42, 44, 45, 46, 47, 48, 49, 52, 53, 54, 57, 58, 59, 61, 62]
def split : Second.Split 5 := ⟨2,2,5,0,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-15),.east⟩
def schedule := 0x6000000001000000000001002000000000001002000000000000000000001000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 42, 44, 45, 46, 47, 48, 49, 52, 53, 54, 57, 58, 59, 61, 62]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 42, 44, 45, 46, 47, 48, 49, 52, 53, 54, 57, 58, 59, 61, 62]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 2472 (start 15) gridSmall64x13693 := runSmall64x13693

theorem grid : Lift.gate 64 14 15 frame split 14074
    (Carrier.stop 64 schedule gridSmall64x13693) = true := by decide +kernel

theorem entered : Lift.Entry rule 14074 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 14074 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=14074) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (14074+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=14074) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 14074 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x13693
