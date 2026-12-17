import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x15105 82 0x1002003004000000001000001002000000000001002000000001002003000001000001002000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 13 "" 16384 1767
#last_grid gridSmall82x15105 runSmall82x15105

namespace Small82x15105
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 56, 58, 62, 63, 66, 67, 68, 71, 73, 74, 79, 80, 81]
def split : Second.Split 7 := ⟨4,0,6,0,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x1002003004000000001000001002000000000001002000000001002003000001000001002000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 56, 58, 62, 63, 66, 67, 68, 71, 73, 74, 79, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 56, 58, 62, 63, 66, 67, 68, 71, 73, 74, 79, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 1767 (start 13) gridSmall82x15105 := runSmall82x15105

theorem grid : Lift.gate 82 21 13 frame split 15328
    (Carrier.stop 82 schedule gridSmall82x15105) = true := by decide +kernel

theorem entered : Lift.Entry rule 15328 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 15328 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=15328) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (15328+i)) 652 (2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=15328) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 15328 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x15105
