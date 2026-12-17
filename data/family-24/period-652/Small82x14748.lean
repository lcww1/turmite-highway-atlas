import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x14748 82 0x8000001000001002000000001000001000000001000000001002003004005000000000001002000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 17 "" 16384 1946
#last_grid gridSmall82x14748 runSmall82x14748

namespace Small82x14748
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 55, 58, 59, 60, 66, 67, 69, 70, 72, 74, 75, 78, 80]
def split : Second.Split 7 := ⟨2,2,7,2,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0x8000001000001002000000001000001000000001000000001002003004005000000000001002000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 58, 59, 60, 66, 67, 69, 70, 72, 74, 75, 78, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 58, 59, 60, 66, 67, 69, 70, 72, 74, 75, 78, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 1946 (start 17) gridSmall82x14748 := runSmall82x14748

theorem grid : Lift.gate 82 15 17 frame split 15241
    (Carrier.stop 82 schedule gridSmall82x14748) = true := by decide +kernel

theorem entered : Lift.Entry rule 15241 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 15241 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=15241) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (15241+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=15241) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 15241 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x14748
