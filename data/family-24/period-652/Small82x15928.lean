import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x15928 82 0x8009000001002000001000001002000001002000000000000001000001000001002003004005006000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 15 "" 16384 2028
#last_grid gridSmall82x15928 runSmall82x15928

namespace Small82x15928
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 54, 61, 63, 65, 66, 67, 68, 71, 74, 76, 79]
def split : Second.Split 7 := ⟨3,3,3,1,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0x8009000001002000001000001002000001002000000000000001000001000001002003004005006000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 61, 63, 65, 66, 67, 68, 71, 74, 76, 79]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 61, 63, 65, 66, 67, 68, 71, 74, 76, 79]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 2028 (start 15) gridSmall82x15928 := runSmall82x15928

theorem grid : Lift.gate 82 13 15 frame split 16125
    (Carrier.stop 82 schedule gridSmall82x15928) = true := by decide +kernel

theorem entered : Lift.Entry rule 16125 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 16125 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=16125) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (16125+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=16125) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 16125 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x15928
