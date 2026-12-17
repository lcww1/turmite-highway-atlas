import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x44709 82 0x100200300400000000000000000000100200300000000000100000000000000000000100000000100200300400500600700800900a00b000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 21 "" 16384 7621
#last_grid gridSmall82x44709 runSmall82x44709

namespace Small82x44709
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 55, 56, 58, 59, 60, 61, 62, 63, 65, 66, 67, 71, 72, 73, 74, 75, 76, 81]
def split : Second.Split 7 := ⟨3,4,3,1,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-13),.south⟩
def schedule := 0x100200300400000000000000000000100200300000000000100000000000000000000100000000100200300400500600700800900a00b000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 55, 56, 58, 59, 60, 61, 62, 63, 65, 66, 67, 71, 72, 73, 74, 75, 76, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 55, 56, 58, 59, 60, 61, 62, 63, 65, 66, 67, 71, 72, 73, 74, 75, 76, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 7621 (start 21) gridSmall82x44709 := runSmall82x44709

theorem grid : Lift.gate 82 20 21 frame split 45207
    (Carrier.stop 82 schedule gridSmall82x44709) = true := by decide +kernel

theorem entered : Lift.Entry rule 45207 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 45207 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=45207) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (45207+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=45207) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 45207 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x44709
