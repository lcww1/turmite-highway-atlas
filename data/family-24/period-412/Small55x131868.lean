import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x131868 55 0x5000000001002003000000001000000001000000001000000000001002003000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 62 "" 16384 30532
#last_grid gridSmall55x131868 runSmall55x131868

namespace Small55x131868
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 37, 38, 39, 41, 42, 44, 45, 47, 48, 52, 53]
def split : Second.Split 4 := ⟨0,1,3,1,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,-30),.south⟩
def schedule := 0x5000000001002003000000001000000001000000001000000000001002003000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 37, 38, 39, 41, 42, 44, 45, 47, 48, 52, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 37, 38, 39, 41, 42, 44, 45, 47, 48, 52, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 30532 (start 62) gridSmall55x131868 := runSmall55x131868

theorem grid : Lift.gate 55 14 62 frame split 132217
    (Carrier.stop 55 schedule gridSmall55x131868) = true := by decide +kernel

theorem entered : Lift.Entry rule 132217 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 132217 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=132217) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (132217+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=132217) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 132217 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x131868
