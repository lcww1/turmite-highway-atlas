import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x12594 88 0x1002000000001002003000001000000001002000000001000001002003000000001002003004000001000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 14 "" 16384 1341
#last_grid gridSmall88x12594 runSmall88x12594

namespace Small88x12594
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 59, 64, 65, 69, 71, 72, 75, 76, 78, 82, 83, 86, 87]
def split : Second.Split 8 := ⟨3,3,2,2,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0x1002000000001002003000001000000001002000000001000001002003000000001002003004000001000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 59, 64, 65, 69, 71, 72, 75, 76, 78, 82, 83, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 59, 64, 65, 69, 71, 72, 75, 76, 78, 82, 83, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 1341 (start 14) gridSmall88x12594 := runSmall88x12594

theorem grid : Lift.gate 88 13 14 frame split 13147
    (Carrier.stop 88 schedule gridSmall88x12594) = true := by decide +kernel

theorem entered : Lift.Entry rule 13147 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 13147 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=13147) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (13147+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=13147) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 13147 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x12594
