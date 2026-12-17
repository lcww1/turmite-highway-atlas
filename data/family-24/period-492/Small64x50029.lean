import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x50029 64 0x1000000000001002003000000000001002000001000001000001000000001000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 22 "" 16384 10882
#last_grid gridSmall64x50029 runSmall64x50029

namespace Small64x50029
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 41, 42, 44, 46, 48, 51, 52, 53, 57, 58, 59, 61, 62, 63]
def split : Second.Split 5 := ⟨0,2,4,2,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-17),.east⟩
def schedule := 0x1000000000001002003000000000001002000001000001000001000000001000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 41, 42, 44, 46, 48, 51, 52, 53, 57, 58, 59, 61, 62, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 41, 42, 44, 46, 48, 51, 52, 53, 57, 58, 59, 61, 62, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 10882 (start 22) gridSmall64x50029 := runSmall64x50029

theorem grid : Lift.gate 64 16 22 frame split 50450
    (Carrier.stop 64 schedule gridSmall64x50029) = true := by decide +kernel

theorem entered : Lift.Entry rule 50450 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 50450 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=50450) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (50450+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=50450) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 50450 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x50029
