import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x12108 88 0x9000001000001002003000000000001002003004005006007000001002000001002000001002003000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1258
#last_grid gridSmall88x12108 runSmall88x12108

namespace Small88x12108
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 60, 64, 67, 70, 78, 79, 80, 84, 86]
def split : Second.Split 8 := ⟨4,1,4,1,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0x9000001000001002003000000000001002003004005006007000001002000001002000001002003000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 64, 67, 70, 78, 79, 80, 84, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 64, 67, 70, 78, 79, 80, 84, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 1258 (start 11) gridSmall88x12108 := runSmall88x12108

theorem grid : Lift.gate 88 13 11 frame split 12661
    (Carrier.stop 88 schedule gridSmall88x12108) = true := by decide +kernel

theorem entered : Lift.Entry rule 12661 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 12661 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=12661) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (12661+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=12661) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 12661 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x12108
