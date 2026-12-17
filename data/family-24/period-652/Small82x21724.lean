import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x21724 82 0x8000001002000001000001002000001000000000001002000000001002000000001002003000001000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 15 "" 16384 3310
#last_grid gridSmall82x21724 runSmall82x21724

namespace Small82x21724
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 54, 56, 60, 61, 64, 65, 68, 69, 70, 72, 75, 77, 80]
def split : Second.Split 7 := ⟨2,1,4,2,4,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x8000001002000001000001002000001000000000001002000000001002000000001002003000001000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 56, 60, 61, 64, 65, 68, 69, 70, 72, 75, 77, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 56, 60, 61, 64, 65, 68, 69, 70, 72, 75, 77, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 3310 (start 15) gridSmall82x21724 := runSmall82x21724

theorem grid : Lift.gate 82 13 15 frame split 22225
    (Carrier.stop 82 schedule gridSmall82x21724) = true := by decide +kernel

theorem entered : Lift.Entry rule 22225 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 22225 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=22225) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (22225+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=22225) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 22225 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x21724
