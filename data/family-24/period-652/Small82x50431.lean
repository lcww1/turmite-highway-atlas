import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x50431 82 0x8000001000000001002003000001000000001002000001000001000000001002000001002003004005000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 25 "" 16384 7072
#last_grid gridSmall82x50431 runSmall82x50431

namespace Small82x50431
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 59, 62, 63, 65, 67, 70, 71, 73, 77, 78, 80]
def split : Second.Split 7 := ⟨3,5,7,1,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-20,8),.west⟩
def schedule := 0x8000001000000001002003000001000000001002000001000001000000001002000001002003004005000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 59, 62, 63, 65, 67, 70, 71, 73, 77, 78, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 59, 62, 63, 65, 67, 70, 71, 73, 77, 78, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 7072 (start 25) gridSmall82x50431 := runSmall82x50431

theorem grid : Lift.gate 82 25 25 frame split 50900
    (Carrier.stop 82 schedule gridSmall82x50431) = true := by decide +kernel

theorem entered : Lift.Entry rule 50900 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 50900 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=50900) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (50900+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=50900) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 50900 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x50431
