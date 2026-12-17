import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x46975 82 0x800000100000100200000100000100000000000100000000000100200000100000000100000000000100200300400500600700800900a00b000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 27 "" 16384 7387
#last_grid gridSmall82x46975 runSmall82x46975

namespace Small82x46975
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 55, 56, 57, 59, 60, 62, 65, 66, 67, 69, 70, 71, 73, 75, 78, 80]
def split : Second.Split 7 := ⟨1,4,6,3,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,21),.west⟩
def schedule := 0x800000100000100200000100000100000000000100000000000100200000100000000100000000000100200300400500600700800900a00b000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 55, 56, 57, 59, 60, 62, 65, 66, 67, 69, 70, 71, 73, 75, 78, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 55, 56, 57, 59, 60, 62, 65, 66, 67, 69, 70, 71, 73, 75, 78, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 7387 (start 27) gridSmall82x46975 := runSmall82x46975

theorem grid : Lift.gate 82 15 27 frame split 47458
    (Carrier.stop 82 schedule gridSmall82x46975) = true := by decide +kernel

theorem entered : Lift.Entry rule 47458 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 47458 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=47458) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (47458+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=47458) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 47458 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x46975
