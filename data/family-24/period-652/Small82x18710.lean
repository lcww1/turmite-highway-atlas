import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x18710 82 0x1002000001002000000001000000000000000001002000001002003000000000000000000001000001002000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 15 "" 16384 2791
#last_grid gridSmall82x18710 runSmall82x18710

namespace Small82x18710
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 54, 56, 57, 58, 59, 60, 61, 65, 68, 69, 70, 71, 72, 74, 75, 78, 81]
def split : Second.Split 7 := ⟨2,0,7,2,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,17),.west⟩
def schedule := 0x1002000001002000000001000000000000000001002000001002003000000000000000000001000001002000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 54, 56, 57, 58, 59, 60, 61, 65, 68, 69, 70, 71, 72, 74, 75, 78, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 54, 56, 57, 58, 59, 60, 61, 65, 68, 69, 70, 71, 72, 74, 75, 78, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 2791 (start 15) gridSmall82x18710 := runSmall82x18710

theorem grid : Lift.gate 82 14 15 frame split 19230
    (Carrier.stop 82 schedule gridSmall82x18710) = true := by decide +kernel

theorem entered : Lift.Entry rule 19230 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 19230 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=19230) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (19230+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=19230) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 19230 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x18710
