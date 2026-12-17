import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x27750 82 0x8009000001000000001002003004005006000000000000001000000000000000001000000001002000000001002003004005006007008009000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 19 "" 16384 3428
#last_grid gridSmall82x27750 runSmall82x27750

namespace Small82x27750
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 53, 54, 57, 58, 60, 61, 62, 63, 64, 66, 67, 68, 69, 76, 77, 79]
def split : Second.Split 7 := ⟨3,5,2,1,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-23),.east⟩
def schedule := 0x8009000001000000001002003004005006000000000000001000000000000000001000000001002000000001002003004005006007008009000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 53, 54, 57, 58, 60, 61, 62, 63, 64, 66, 67, 68, 69, 76, 77, 79]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 53, 54, 57, 58, 60, 61, 62, 63, 64, 66, 67, 68, 69, 76, 77, 79]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 3428 (start 19) gridSmall82x27750 := runSmall82x27750

theorem grid : Lift.gate 82 15 19 frame split 28230
    (Carrier.stop 82 schedule gridSmall82x27750) = true := by decide +kernel

theorem entered : Lift.Entry rule 28230 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 28230 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=28230) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (28230+i)) 652 (2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=28230) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 28230 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x27750
