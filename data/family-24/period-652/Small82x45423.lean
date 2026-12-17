import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x45423 82 0x800000000100000000100000000000100000100000000100200300400000100200000100000000000000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 29 "" 16384 7107
#last_grid gridSmall82x45423 runSmall82x45423

namespace Small82x45423
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 54, 55, 56, 57, 59, 62, 67, 68, 70, 72, 73, 74, 76, 77, 79, 80]
def split : Second.Split 7 := ⟨4,4,6,0,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-23,7),.west⟩
def schedule := 0x800000000100000000100000000000100000100000000100200300400000100200000100000000000000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 54, 55, 56, 57, 59, 62, 67, 68, 70, 72, 73, 74, 76, 77, 79, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 54, 55, 56, 57, 59, 62, 67, 68, 70, 72, 73, 74, 76, 77, 79, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 7107 (start 29) gridSmall82x45423 := runSmall82x45423

theorem grid : Lift.gate 82 26 29 frame split 45882
    (Carrier.stop 82 schedule gridSmall82x45423) = true := by decide +kernel

theorem entered : Lift.Entry rule 45882 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 45882 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=45882) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (45882+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=45882) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 45882 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x45423
