import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x27586 88 0x900a00b000001000000001000001000001000001002003000000000001002000000000001002003004005000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 16 "" 16384 3580
#last_grid gridSmall88x27586 runSmall88x27586

namespace Small88x27586
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 64, 65, 66, 69, 70, 71, 75, 77, 79, 81, 82, 84]
def split : Second.Split 8 := ⟨4,1,6,1,5,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-10),.south⟩
def schedule := 0x900a00b000001000000001000001000001000001002003000000000001002000000000001002003004005000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 64, 65, 66, 69, 70, 71, 75, 77, 79, 81, 82, 84]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 64, 65, 66, 69, 70, 71, 75, 77, 79, 81, 82, 84]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3580 (start 16) gridSmall88x27586 := runSmall88x27586

theorem grid : Lift.gate 88 20 16 frame split 27773
    (Carrier.stop 88 schedule gridSmall88x27586) = true := by decide +kernel

theorem entered : Lift.Entry rule 27773 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 27773 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=27773) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (27773+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=27773) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 27773 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x27586
