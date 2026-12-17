import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x12313 82 0x8009000000001000000001002003000000000000000000000001000000000001002000001002003004000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 11 "" 16384 1438
#last_grid gridSmall82x12313 runSmall82x12313

namespace Small82x12313
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 58, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 75, 76, 78, 79]
def split : Second.Split 7 := ⟨0,3,1,4,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0x8009000000001000000001002003000000000000000000000001000000000001002000001002003004000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 58, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 75, 76, 78, 79]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 58, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 75, 76, 78, 79]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 1438 (start 11) gridSmall82x12313 := runSmall82x12313

theorem grid : Lift.gate 82 16 11 frame split 12878
    (Carrier.stop 82 schedule gridSmall82x12313) = true := by decide +kernel

theorem entered : Lift.Entry rule 12878 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 12878 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=12878) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (12878+i)) 652 (2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=12878) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 12878 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x12313
