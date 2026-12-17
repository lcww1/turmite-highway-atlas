import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x350076 55 0x5006000001002000001000001000000000000001002000000000000001002003004005006007000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 66 "" 16384 87651
#last_grid gridSmall55x350076 runSmall55x350076

namespace Small55x350076
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 36, 37, 38, 39, 42, 43, 44, 45, 47, 49, 52]
def split : Second.Split 4 := ⟨0,2,4,1,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,30),.north⟩
def schedule := 0x5006000001002000001000001000000000000001002000000000000001002003004005006007000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 36, 37, 38, 39, 42, 43, 44, 45, 47, 49, 52]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 36, 37, 38, 39, 42, 43, 44, 45, 47, 49, 52]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 87651 (start 66) gridSmall55x350076 := runSmall55x350076

theorem grid : Lift.gate 55 33 66 frame split 350393
    (Carrier.stop 55 schedule gridSmall55x350076) = true := by decide +kernel

theorem entered : Lift.Entry rule 350393 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 350393 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=350393) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (350393+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=350393) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 350393 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x350076
