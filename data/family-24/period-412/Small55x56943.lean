import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x56943 55 0x5000000001002003004000001002003000000001000001002000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 30 "" 16384 11587
#last_grid gridSmall55x56943 runSmall55x56943

namespace Small55x56943
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 35, 37, 40, 42, 43, 47, 52, 53]
def split : Second.Split 4 := ⟨0,0,2,1,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-28),.east⟩
def schedule := 0x5000000001002003004000001002003000000001000001002000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 40, 42, 43, 47, 52, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 40, 42, 43, 47, 52, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 11587 (start 30) gridSmall55x56943 := runSmall55x56943

theorem grid : Lift.gate 55 15 30 frame split 57292
    (Carrier.stop 55 schedule gridSmall55x56943) = true := by decide +kernel

theorem entered : Lift.Entry rule 57292 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 57292 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=57292) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (57292+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=57292) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 57292 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x56943
