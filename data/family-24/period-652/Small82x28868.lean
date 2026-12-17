import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x28868 82 0x800900a000001000000000001000000001000001002000000000001000000001002003004005006000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 21 "" 16384 4460
#last_grid gridSmall82x28868 runSmall82x28868

namespace Small82x28868
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 54, 61, 62, 64, 65, 66, 69, 71, 72, 74, 75, 76, 78]
def split : Second.Split 7 := ⟨3,2,3,1,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0x800900a000001000000000001000000001000001002000000000001000000001002003004005006000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 61, 62, 64, 65, 66, 69, 71, 72, 74, 75, 76, 78]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 61, 62, 64, 65, 66, 69, 71, 72, 74, 75, 76, 78]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 4460 (start 21) gridSmall82x28868 := runSmall82x28868

theorem grid : Lift.gate 82 13 21 frame split 29353
    (Carrier.stop 82 schedule gridSmall82x28868) = true := by decide +kernel

theorem entered : Lift.Entry rule 29353 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 29353 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=29353) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (29353+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=29353) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 29353 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x28868
