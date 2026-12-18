import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x27157 88 0x9000001002000000001002000000001000000000001000000000000000000001000000000001000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 3932
#last_grid gridSmall88x27157 runSmall88x27157

namespace Small88x27157
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79, 82, 83, 86]
def split : Second.Split 8 := ⟨3,6,3,2,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(30,-1),.north⟩
def schedule := 0x9000001002000000001002000000001000000000001000000000000000000001000000000001000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79, 82, 83, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 78, 79, 82, 83, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3932 (start 11) gridSmall88x27157 := runSmall88x27157

theorem grid : Lift.gate 88 21 11 frame split 27683
    (Carrier.stop 88 schedule gridSmall88x27157) = true := by decide +kernel

theorem entered : Lift.Entry rule 27683 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 27683 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=27683) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (27683+i)) 732 (2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=27683) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 27683 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x27157
