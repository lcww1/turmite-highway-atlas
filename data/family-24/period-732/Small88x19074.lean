import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x19074 88 0x1000000001002003000000001000001000000000000000001000001002003004005000000001002000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 2417
#last_grid gridSmall88x19074 runSmall88x19074

namespace Small88x19074
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 69, 71, 72, 73, 74, 75, 77, 79, 80, 84, 85, 87]
def split : Second.Split 8 := ⟨4,4,7,1,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1000000001002003000000001000001000000000000000001000001002003004005000000001002000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 69, 71, 72, 73, 74, 75, 77, 79, 80, 84, 85, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 69, 71, 72, 73, 74, 75, 77, 79, 80, 84, 85, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2417 (start 11) gridSmall88x19074 := runSmall88x19074

theorem grid : Lift.gate 88 14 11 frame split 19263
    (Carrier.stop 88 schedule gridSmall88x19074) = true := by decide +kernel

theorem entered : Lift.Entry rule 19263 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 19263 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=19263) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (19263+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=19263) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 19263 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x19074
