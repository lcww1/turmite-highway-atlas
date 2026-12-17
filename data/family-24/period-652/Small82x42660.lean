import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x42660 82 0x1000001002000001000001000001000001002000000000000001002003004000000001000000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 20 "" 16384 6764
#last_grid gridSmall82x42660 runSmall82x42660

namespace Small82x42660
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 55, 56, 58, 59, 64, 65, 66, 67, 70, 72, 74, 76, 79, 81]
def split : Second.Split 7 := ⟨0,1,5,4,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0x1000001002000001000001000001000001002000000000000001002003004000000001000000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 56, 58, 59, 64, 65, 66, 67, 70, 72, 74, 76, 79, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 56, 58, 59, 64, 65, 66, 67, 70, 72, 74, 76, 79, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 6764 (start 20) gridSmall82x42660 := runSmall82x42660

theorem grid : Lift.gate 82 13 20 frame split 43225
    (Carrier.stop 82 schedule gridSmall82x42660) = true := by decide +kernel

theorem entered : Lift.Entry rule 43225 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 43225 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=43225) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (43225+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=43225) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 43225 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x42660
