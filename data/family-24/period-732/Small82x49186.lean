import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x49186 82 0x100200300400000100000000000000100000000000000100200000000100200000100000000100000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 42 "" 16384 6106
#last_grid gridSmall82x49186 runSmall82x49186

namespace Small82x49186
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 54, 56, 57, 59, 62, 63, 66, 67, 68, 69, 71, 72, 73, 74, 76, 81]
def split : Second.Split 7 := ⟨3,5,1,1,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-36,-10),.west⟩
def schedule := 0x100200300400000100000000000000100000000000000100200000000100200000100000000100000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 54, 56, 57, 59, 62, 63, 66, 67, 68, 69, 71, 72, 73, 74, 76, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 54, 56, 57, 59, 62, 63, 66, 67, 68, 69, 71, 72, 73, 74, 76, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 6106 (start 42) gridSmall82x49186 := runSmall82x49186

theorem grid : Lift.gate 82 43 42 frame split 49664
    (Carrier.stop 82 schedule gridSmall82x49186) = true := by decide +kernel

theorem entered : Lift.Entry rule 49664 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 49664 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=49664) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (49664+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=49664) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 49664 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x49186
