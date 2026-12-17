import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x33264 82 0x1000000000001000001000000001000001002000000000000001000001002003004005000000000001000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 22 "" 16384 4718
#last_grid gridSmall82x33264 runSmall82x33264

namespace Small82x33264
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 54, 55, 56, 62, 64, 65, 66, 67, 70, 72, 73, 75, 77, 78, 79, 81]
def split : Second.Split 7 := ⟨3,0,4,1,5,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x1000000000001000001000000001000001002000000000000001000001002003004005000000000001000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 54, 55, 56, 62, 64, 65, 66, 67, 70, 72, 73, 75, 77, 78, 79, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 54, 55, 56, 62, 64, 65, 66, 67, 70, 72, 73, 75, 77, 78, 79, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 4718 (start 22) gridSmall82x33264 := runSmall82x33264

theorem grid : Lift.gate 82 13 22 frame split 33765
    (Carrier.stop 82 schedule gridSmall82x33264) = true := by decide +kernel

theorem entered : Lift.Entry rule 33765 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 33765 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=33765) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (33765+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=33765) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 33765 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x33264
