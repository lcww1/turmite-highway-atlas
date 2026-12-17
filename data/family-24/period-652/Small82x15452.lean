import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x15452 82 0x8000001000000000000001002000000001002003004000001002000001000000001000000001002000001000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 15 "" 16384 1979
#last_grid gridSmall82x15452 runSmall82x15452

namespace Small82x15452
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 54, 57, 58, 60, 61, 63, 66, 71, 72, 75, 76, 77, 78, 80]
def split : Second.Split 7 := ⟨2,0,6,2,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x8000001000000000000001002000000001002003004000001002000001000000001000000001002000001000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 54, 57, 58, 60, 61, 63, 66, 71, 72, 75, 76, 77, 78, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 54, 57, 58, 60, 61, 63, 66, 71, 72, 75, 76, 77, 78, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 1979 (start 15) gridSmall82x15452 := runSmall82x15452

theorem grid : Lift.gate 82 19 15 frame split 15964
    (Carrier.stop 82 schedule gridSmall82x15452) = true := by decide +kernel

theorem entered : Lift.Entry rule 15964 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 15964 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=15964) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (15964+i)) 652 (2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=15964) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 15964 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x15452
