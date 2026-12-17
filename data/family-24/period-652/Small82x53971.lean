import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x53971 82 0x1002003004000000000000000001002000000000000000000000001002000001002003004005000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 22 "" 16384 8936
#last_grid gridSmall82x53971 runSmall82x53971

namespace Small82x53971
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 58, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 79, 80, 81]
def split : Second.Split 7 := ⟨3,5,0,1,0,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,21),.north⟩
def schedule := 0x1002003004000000000000000001002000000000000000000000001002000001002003004005000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 58, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 79, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 58, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 79, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 8936 (start 22) gridSmall82x53971 := runSmall82x53971

theorem grid : Lift.gate 82 13 22 frame split 54443
    (Carrier.stop 82 schedule gridSmall82x53971) = true := by decide +kernel

theorem entered : Lift.Entry rule 54443 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 54443 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=54443) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (54443+i)) 652 (2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=54443) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 54443 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x53971
