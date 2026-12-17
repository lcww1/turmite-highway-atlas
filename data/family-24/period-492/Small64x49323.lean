import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x49323 64 0x6000000000000001000000001002000000001002000000000000000001002000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 34 "" 16384 10365
#last_grid gridSmall64x49323 runSmall64x49323

namespace Small64x49323
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 40, 41, 42, 45, 46, 47, 48, 49, 52, 53, 56, 57, 59, 60, 61, 62]
def split : Second.Split 5 := ⟨0,1,2,2,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,-24),.east⟩
def schedule := 0x6000000000000001000000001002000000001002000000000000000001002000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 45, 46, 47, 48, 49, 52, 53, 56, 57, 59, 60, 61, 62]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 45, 46, 47, 48, 49, 52, 53, 56, 57, 59, 60, 61, 62]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 10365 (start 34) gridSmall64x49323 := runSmall64x49323

theorem grid : Lift.gate 64 15 34 frame split 49712
    (Carrier.stop 64 schedule gridSmall64x49323) = true := by decide +kernel

theorem entered : Lift.Entry rule 49712 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 49712 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=49712) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (49712+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=49712) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 49712 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x49323
