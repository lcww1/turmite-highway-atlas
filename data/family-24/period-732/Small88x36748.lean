import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x36748 88 0x900a000000000001002003000000001002003000000001002003004000000000000001000001000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 16 "" 16384 5594
#last_grid gridSmall88x36748 runSmall88x36748

namespace Small88x36748
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 65, 66, 67, 68, 73, 74, 78, 79, 83, 84, 85]
def split : Second.Split 8 := ⟨3,5,4,2,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-16),.south⟩
def schedule := 0x900a000000000001002003000000001002003000000001002003004000000000000001000001000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 65, 66, 67, 68, 73, 74, 78, 79, 83, 84, 85]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 65, 66, 67, 68, 73, 74, 78, 79, 83, 84, 85]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 5594 (start 16) gridSmall88x36748 := runSmall88x36748

theorem grid : Lift.gate 88 16 16 frame split 37325
    (Carrier.stop 88 schedule gridSmall88x36748) = true := by decide +kernel

theorem entered : Lift.Entry rule 37325 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 37325 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=37325) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (37325+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=37325) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 37325 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x36748
