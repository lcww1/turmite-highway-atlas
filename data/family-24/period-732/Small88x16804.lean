import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x16804 88 0x900000100000000000000000100000000100000000000000000100200300000000000100200300400500000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 15 "" 16384 1907
#last_grid gridSmall88x16804 runSmall88x16804

namespace Small88x16804
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 59, 65, 66, 67, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 86]
def split : Second.Split 8 := ⟨3,5,6,2,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,18),.north⟩
def schedule := 0x900000100000000000000000100000000100000000000000000100200300000000000100200300400500000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 65, 66, 67, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 65, 66, 67, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 84, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 1907 (start 15) gridSmall88x16804 := runSmall88x16804

theorem grid : Lift.gate 88 13 15 frame split 17381
    (Carrier.stop 88 schedule gridSmall88x16804) = true := by decide +kernel

theorem entered : Lift.Entry rule 17381 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 17381 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=17381) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (17381+i)) 732 (2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=17381) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 17381 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x16804
