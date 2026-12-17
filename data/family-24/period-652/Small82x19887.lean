import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x19887 82 0x1000001000001000000000000000001000000000001000000000000000001000001002000000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 13 "" 16384 3090
#last_grid gridSmall82x19887 runSmall82x19887

namespace Small82x19887
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 55, 56, 59, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 77, 79, 81]
def split : Second.Split 7 := ⟨1,4,1,3,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0x1000001000001000000000000000001000000000001000000000000000001000001002000000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 56, 59, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 77, 79, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 56, 59, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 77, 79, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 3090 (start 13) gridSmall82x19887 := runSmall82x19887

theorem grid : Lift.gate 82 20 13 frame split 20070
    (Carrier.stop 82 schedule gridSmall82x19887) = true := by decide +kernel

theorem entered : Lift.Entry rule 20070 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 20070 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=20070) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (20070+i)) 652 (2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=20070) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 20070 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x19887
