import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x51712 82 0x100000000000000100000000000100200000000000000100000100000100200000000100200300000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 31 "" 16384 7232
#last_grid gridSmall82x51712 runSmall82x51712

namespace Small82x51712
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 54, 58, 59, 62, 64, 66, 67, 68, 69, 72, 73, 74, 76, 77, 78, 79, 81]
def split : Second.Split 7 := ⟨3,5,6,1,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-26,26),.west⟩
def schedule := 0x100000000000000100000000000100200000000000000100000100000100200000000100200300000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 54, 58, 59, 62, 64, 66, 67, 68, 69, 72, 73, 74, 76, 77, 78, 79, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 54, 58, 59, 62, 64, 66, 67, 68, 69, 72, 73, 74, 76, 77, 78, 79, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 7232 (start 31) gridSmall82x51712 := runSmall82x51712

theorem grid : Lift.gate 82 15 31 frame split 52192
    (Carrier.stop 82 schedule gridSmall82x51712) = true := by decide +kernel

theorem entered : Lift.Entry rule 52192 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 52192 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=52192) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (52192+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=52192) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 52192 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x51712
