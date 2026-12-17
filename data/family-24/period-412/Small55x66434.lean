import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x66434 55 0x5006000000000001000001002003000001000001002000000001002000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 32 "" 16384 12977
#last_grid gridSmall55x66434 runSmall55x66434

namespace Small55x66434
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 35, 38, 39, 42, 44, 48, 50, 51, 52]
def split : Second.Split 4 := ⟨1,2,1,0,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-29),.south⟩
def schedule := 0x5006000000000001000001002003000001000001002000000001002000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 35, 38, 39, 42, 44, 48, 50, 51, 52]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 35, 38, 39, 42, 44, 48, 50, 51, 52]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 12977 (start 32) gridSmall55x66434 := runSmall55x66434

theorem grid : Lift.gate 55 17 32 frame split 66743
    (Carrier.stop 55 schedule gridSmall55x66434) = true := by decide +kernel

theorem entered : Lift.Entry rule 66743 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 66743 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=66743) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (66743+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=66743) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 66743 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x66434
