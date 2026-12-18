import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x30026 88 0x900a00b00c000000000001002003000000000000001000001002003004000001000001002003000001002000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 19 "" 16384 3403
#last_grid gridSmall88x30026 runSmall88x30026

namespace Small88x30026
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 61, 65, 67, 72, 74, 75, 76, 77, 81, 82, 83]
def split : Second.Split 8 := ⟨3,5,2,2,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0x900a00b00c000000000001002003000000000000001000001002003004000001000001002003000001002000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 61, 65, 67, 72, 74, 75, 76, 77, 81, 82, 83]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 61, 65, 67, 72, 74, 75, 76, 77, 81, 82, 83]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3403 (start 19) gridSmall88x30026 := runSmall88x30026

theorem grid : Lift.gate 88 15 19 frame split 30603
    (Carrier.stop 88 schedule gridSmall88x30026) = true := by decide +kernel

theorem entered : Lift.Entry rule 30603 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 30603 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=30603) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (30603+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=30603) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 30603 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x30026
