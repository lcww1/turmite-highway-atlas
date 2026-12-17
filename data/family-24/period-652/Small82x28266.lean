import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x28266 82 0x1000000001000001002003004000000000000000001002000000001002003004005000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 19 "" 16384 3889
#last_grid gridSmall82x28266 runSmall82x28266

namespace Small82x28266
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 55, 61, 62, 65, 66, 67, 68, 69, 74, 76, 77, 79, 80, 81]
def split : Second.Split 7 := ⟨0,5,5,4,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1000000001000001002003004000000000000000001002000000001002003004005000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 61, 62, 65, 66, 67, 68, 69, 74, 76, 77, 79, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 61, 62, 65, 66, 67, 68, 69, 74, 76, 77, 79, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 3889 (start 19) gridSmall82x28266 := runSmall82x28266

theorem grid : Lift.gate 82 13 19 frame split 28751
    (Carrier.stop 82 schedule gridSmall82x28266) = true := by decide +kernel

theorem entered : Lift.Entry rule 28751 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 28751 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=28751) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (28751+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=28751) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 28751 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x28266
