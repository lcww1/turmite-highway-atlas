import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x20626 88 0x9000001000001002003000000000000000000001000000000000000001002000000001000001000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 14 "" 16384 3005
#last_grid gridSmall88x20626 runSmall88x20626

namespace Small88x20626
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 65, 66, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 84, 86]
def split : Second.Split 8 := ⟨4,2,7,1,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x9000001000001002003000000000000000000001000000000000000001002000000001000001000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 65, 66, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 84, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 63, 65, 66, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 84, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3005 (start 14) gridSmall88x20626 := runSmall88x20626

theorem grid : Lift.gate 88 13 14 frame split 21171
    (Carrier.stop 88 schedule gridSmall88x20626) = true := by decide +kernel

theorem entered : Lift.Entry rule 21171 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 21171 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=21171) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (21171+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=21171) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 21171 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x20626
