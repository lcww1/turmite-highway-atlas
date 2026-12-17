import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x122509 55 0x5006000001002000001002003004000001000001000000001000000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 48 "" 16384 26515
#last_grid gridSmall55x122509 runSmall55x122509

namespace Small55x122509
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 35, 36, 37, 39, 40, 42, 44, 49, 52]
def split : Second.Split 4 := ⟨1,0,0,0,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-43,39),.west⟩
def schedule := 0x5006000001002000001002003004000001000001000000001000000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 35, 36, 37, 39, 40, 42, 44, 49, 52]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 35, 36, 37, 39, 40, 42, 44, 49, 52]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 26515 (start 48) gridSmall55x122509 := runSmall55x122509

theorem grid : Lift.gate 55 16 48 frame split 122834
    (Carrier.stop 55 schedule gridSmall55x122509) = true := by decide +kernel

theorem entered : Lift.Entry rule 122834 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 122834 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=122834) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (122834+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=122834) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 122834 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x122509
