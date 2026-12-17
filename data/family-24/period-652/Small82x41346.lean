import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x41346 82 0x100000000000000100000000100000000100000000000000000100200300000000000100200000100200300400500600700800900a00b000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 23 "" 16384 6208
#last_grid gridSmall82x41346 runSmall82x41346

namespace Small82x41346
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 55, 58, 59, 60, 64, 65, 66, 67, 68, 70, 71, 73, 74, 76, 77, 78, 79, 81]
def split : Second.Split 7 := ⟨4,1,1,0,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-20),.south⟩
def schedule := 0x100000000000000100000000100000000100000000000000000100200300000000000100200000100200300400500600700800900a00b000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 55, 58, 59, 60, 64, 65, 66, 67, 68, 70, 71, 73, 74, 76, 77, 78, 79, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 55, 58, 59, 60, 64, 65, 66, 67, 68, 70, 71, 73, 74, 76, 77, 78, 79, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 6208 (start 23) gridSmall82x41346 := runSmall82x41346

theorem grid : Lift.gate 82 14 23 frame split 41601
    (Carrier.stop 82 schedule gridSmall82x41346) = true := by decide +kernel

theorem entered : Lift.Entry rule 41601 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 41601 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=41601) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (41601+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=41601) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 41601 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x41346
