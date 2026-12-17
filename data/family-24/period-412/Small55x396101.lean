import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x396101 55 0x5006000001000001000001002003004000000001002003004005000001002003004005006007000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 68 "" 16384 71130
#last_grid gridSmall55x396101 runSmall55x396101

namespace Small55x396101
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 36, 42, 43, 48, 50, 52]
def split : Second.Split 4 := ⟨0,1,4,1,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-69),.east⟩
def schedule := 0x5006000001000001000001002003004000000001002003004005000001002003004005006007000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 36, 42, 43, 48, 50, 52]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 36, 42, 43, 48, 50, 52]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 71130 (start 68) gridSmall55x396101 := runSmall55x396101

theorem grid : Lift.gate 55 21 68 frame split 396430
    (Carrier.stop 55 schedule gridSmall55x396101) = true := by decide +kernel

theorem entered : Lift.Entry rule 396430 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 396430 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=396430) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (396430+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=396430) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 396430 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x396101
