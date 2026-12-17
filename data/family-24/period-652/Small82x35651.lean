import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x35651 82 0x800000100000000100000000100200300400000100000100000100200300400500600000000000100200300400500600700800900a00b00c000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 31 "" 16384 4036
#last_grid gridSmall82x35651 runSmall82x35651

namespace Small82x35651
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 56, 57, 58, 65, 67, 69, 74, 75, 77, 78, 80]
def split : Second.Split 7 := ⟨4,3,7,0,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-26,18),.west⟩
def schedule := 0x800000100000000100000000100200300400000100000100000100200300400500600000000000100200300400500600700800900a00b00c000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 56, 57, 58, 65, 67, 69, 74, 75, 77, 78, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 56, 57, 58, 65, 67, 69, 74, 75, 77, 78, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 4036 (start 31) gridSmall82x35651 := runSmall82x35651

theorem grid : Lift.gate 82 15 31 frame split 36148
    (Carrier.stop 82 schedule gridSmall82x35651) = true := by decide +kernel

theorem entered : Lift.Entry rule 36148 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 36148 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=36148) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (36148+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=36148) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 36148 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x35651
