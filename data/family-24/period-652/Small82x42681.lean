import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x42681 82 0x100000000000100000100200000100200000000000000000000000100000100200000000000100200300400500600700800900a00b000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 31 "" 16384 6568
#last_grid gridSmall82x42681 runSmall82x42681

namespace Small82x42681
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 55, 56, 57, 60, 62, 63, 64, 65, 66, 67, 68, 71, 74, 76, 77, 78, 80, 81]
def split : Second.Split 7 := ⟨2,5,4,2,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-23,-4),.south⟩
def schedule := 0x100000000000100000100200000100200000000000000000000000100000100200000000000100200300400500600700800900a00b000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 55, 56, 57, 60, 62, 63, 64, 65, 66, 67, 68, 71, 74, 76, 77, 78, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 55, 56, 57, 60, 62, 63, 64, 65, 66, 67, 68, 71, 74, 76, 77, 78, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 6568 (start 31) gridSmall82x42681 := runSmall82x42681

theorem grid : Lift.gate 82 25 31 frame split 43149
    (Carrier.stop 82 schedule gridSmall82x42681) = true := by decide +kernel

theorem entered : Lift.Entry rule 43149 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 43149 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=43149) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (43149+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=43149) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 43149 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x42681
