import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x29706 82 0x8009000000000000001000001002000001000001000000001000000000000000000000001002003004000001002003004005006007008009000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 19 "" 16384 4143
#last_grid gridSmall82x29706 runSmall82x29706

namespace Small82x29706
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 53, 58, 59, 60, 61, 62, 63, 64, 66, 67, 69, 71, 74, 76, 77, 78, 79]
def split : Second.Split 7 := ⟨3,5,1,1,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,4),.east⟩
def schedule := 0x8009000000000000001000001002000001000001000000001000000000000000000000001002003004000001002003004005006007008009000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 53, 58, 59, 60, 61, 62, 63, 64, 66, 67, 69, 71, 74, 76, 77, 78, 79]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 53, 58, 59, 60, 61, 62, 63, 64, 66, 67, 69, 71, 74, 76, 77, 78, 79]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 4143 (start 19) gridSmall82x29706 := runSmall82x29706

theorem grid : Lift.gate 82 32 19 frame split 30176
    (Carrier.stop 82 schedule gridSmall82x29706) = true := by decide +kernel

theorem entered : Lift.Entry rule 30176 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 30176 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=30176) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (30176+i)) 652 (2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=30176) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 30176 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x29706
