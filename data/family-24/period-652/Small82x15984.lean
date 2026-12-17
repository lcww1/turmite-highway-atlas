import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x15984 82 0x1002000000001000001002003004000001002000000001000000001000001002003004005006000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 13 "" 16384 2106
#last_grid gridSmall82x15984 runSmall82x15984

namespace Small82x15984
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 54, 61, 63, 64, 66, 67, 70, 75, 77, 78, 81]
def split : Second.Split 7 := ⟨3,5,3,1,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0x1002000000001000001002003004000001002000000001000000001000001002003004005006000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 61, 63, 64, 66, 67, 70, 75, 77, 78, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 61, 63, 64, 66, 67, 70, 75, 77, 78, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 2106 (start 13) gridSmall82x15984 := runSmall82x15984

theorem grid : Lift.gate 82 13 13 frame split 16445
    (Carrier.stop 82 schedule gridSmall82x15984) = true := by decide +kernel

theorem entered : Lift.Entry rule 16445 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 16445 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=16445) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (16445+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=16445) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 16445 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x15984
