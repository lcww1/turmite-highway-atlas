import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x11659 82 0x8000000000000000000000001000001000001002000001002003000001002003000001000001002003000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 11 "" 16384 1287
#last_grid gridSmall82x11659 runSmall82x11659

namespace Small82x11659
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 57, 59, 63, 67, 70, 72, 74, 75, 76, 77, 78, 79, 80]
def split : Second.Split 7 := ⟨2,5,6,2,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x8000000000000000000000001000001000001002000001002003000001002003000001000001002003000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 57, 59, 63, 67, 70, 72, 74, 75, 76, 77, 78, 79, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 57, 59, 63, 67, 70, 72, 74, 75, 76, 77, 78, 79, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 1287 (start 11) gridSmall82x11659 := runSmall82x11659

theorem grid : Lift.gate 82 21 11 frame split 12128
    (Carrier.stop 82 schedule gridSmall82x11659) = true := by decide +kernel

theorem entered : Lift.Entry rule 12128 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 12128 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=12128) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (12128+i)) 652 (2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=12128) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 12128 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x11659
