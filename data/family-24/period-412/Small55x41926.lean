import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x41926 55 0x1000001002003000000001000001000001002000000001002000000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 30 "" 16384 8810
#last_grid gridSmall55x41926 runSmall55x41926

namespace Small55x41926
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 34, 35, 36, 39, 40, 43, 45, 47, 48, 52, 54]
def split : Second.Split 4 := ⟨0,2,3,1,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,33),.north⟩
def schedule := 0x1000001002003000000001000001000001002000000001002000000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 34, 35, 36, 39, 40, 43, 45, 47, 48, 52, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 34, 35, 36, 39, 40, 43, 45, 47, 48, 52, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 8810 (start 30) gridSmall55x41926 := runSmall55x41926

theorem grid : Lift.gate 55 13 30 frame split 42275
    (Carrier.stop 55 schedule gridSmall55x41926) = true := by decide +kernel

theorem entered : Lift.Entry rule 42275 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 42275 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=42275) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (42275+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=42275) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 42275 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x41926
