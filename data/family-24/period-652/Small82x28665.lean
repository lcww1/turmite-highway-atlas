import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x28665 82 0x1000001002000000000001002003000001002000001000001000000001002003004005000000000001002000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 22 "" 16384 3701
#last_grid gridSmall82x28665 runSmall82x28665

namespace Small82x28665
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 54, 55, 56, 62, 63, 65, 67, 70, 74, 75, 76, 79, 81]
def split : Second.Split 7 := ⟨3,3,7,1,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,15),.west⟩
def schedule := 0x1000001002000000000001002003000001002000001000001000000001002003004005000000000001002000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 54, 55, 56, 62, 63, 65, 67, 70, 74, 75, 76, 79, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 54, 55, 56, 62, 63, 65, 67, 70, 74, 75, 76, 79, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 3701 (start 22) gridSmall82x28665 := runSmall82x28665

theorem grid : Lift.gate 82 14 22 frame split 29142
    (Carrier.stop 82 schedule gridSmall82x28665) = true := by decide +kernel

theorem entered : Lift.Entry rule 29142 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 29142 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=29142) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (29142+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=29142) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 29142 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x28665
