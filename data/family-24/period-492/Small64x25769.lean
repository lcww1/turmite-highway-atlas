import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x25769 64 0x6000001000001000000000000000001002003000000000001000000000001002003004000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 38 "" 16384 4315
#last_grid gridSmall64x25769 runSmall64x25769

namespace Small64x25769
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 44, 45, 46, 48, 49, 50, 54, 55, 56, 57, 58, 60, 62]
def split : Second.Split 5 := ⟨2,1,5,0,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-32,-13),.south⟩
def schedule := 0x6000001000001000000000000000001002003000000000001000000000001002003004000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 44, 45, 46, 48, 49, 50, 54, 55, 56, 57, 58, 60, 62]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 44, 45, 46, 48, 49, 50, 54, 55, 56, 57, 58, 60, 62]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 4315 (start 38) gridSmall64x25769 := runSmall64x25769

theorem grid : Lift.gate 64 16 38 frame split 26135
    (Carrier.stop 64 schedule gridSmall64x25769) = true := by decide +kernel

theorem entered : Lift.Entry rule 26135 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 26135 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=26135) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (26135+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=26135) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 26135 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x25769
