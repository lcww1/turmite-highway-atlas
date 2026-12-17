import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x20921 82 0x1000001000000000001000000000001000000001002003004000001002000000000001002000000000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 19 "" 16384 2882
#last_grid gridSmall82x20921 runSmall82x20921

namespace Small82x20921
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 52, 53, 54, 57, 58, 59, 62, 67, 68, 70, 71, 72, 74, 75, 76, 78, 80, 81]
def split : Second.Split 7 := ⟨4,4,5,0,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,20),.west⟩
def schedule := 0x1000001000000000001000000000001000000001002003004000001002000000000001002000000000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 53, 54, 57, 58, 59, 62, 67, 68, 70, 71, 72, 74, 75, 76, 78, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 53, 54, 57, 58, 59, 62, 67, 68, 70, 71, 72, 74, 75, 76, 78, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 2882 (start 19) gridSmall82x20921 := runSmall82x20921

theorem grid : Lift.gate 82 15 19 frame split 21380
    (Carrier.stop 82 schedule gridSmall82x20921) = true := by decide +kernel

theorem entered : Lift.Entry rule 21380 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 21380 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=21380) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (21380+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=21380) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 21380 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x20921
