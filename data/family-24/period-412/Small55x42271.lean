import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x42271 55 0x1002003000001002000000001000001002003004000000000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 29 "" 16384 8728
#last_grid gridSmall55x42271 runSmall55x42271

namespace Small55x42271
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 35, 36, 37, 42, 44, 45, 48, 52, 53, 54]
def split : Second.Split 4 := ⟨0,1,1,1,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,30),.west⟩
def schedule := 0x1002003000001002000000001000001002003004000000000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 35, 36, 37, 42, 44, 45, 48, 52, 53, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 35, 36, 37, 42, 44, 45, 48, 52, 53, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 8728 (start 29) gridSmall55x42271 := runSmall55x42271

theorem grid : Lift.gate 55 15 29 frame split 42600
    (Carrier.stop 55 schedule gridSmall55x42271) = true := by decide +kernel

theorem entered : Lift.Entry rule 42600 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 42600 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=42600) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (42600+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=42600) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 42600 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x42271
