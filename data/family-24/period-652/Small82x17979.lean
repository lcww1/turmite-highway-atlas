import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x17979 82 0x1002003000000000000001002000000000001002000001000001000001000001002000000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 14 "" 16384 2431
#last_grid gridSmall82x17979 runSmall82x17979

namespace Small82x17979
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 55, 56, 59, 61, 63, 65, 68, 69, 70, 73, 74, 75, 76, 80, 81]
def split : Second.Split 7 := ⟨2,4,6,2,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x1002003000000000000001002000000000001002000001000001000001000001002000000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 56, 59, 61, 63, 65, 68, 69, 70, 73, 74, 75, 76, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 56, 59, 61, 63, 65, 68, 69, 70, 73, 74, 75, 76, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 2431 (start 14) gridSmall82x17979 := runSmall82x17979

theorem grid : Lift.gate 82 21 14 frame split 18456
    (Carrier.stop 82 schedule gridSmall82x17979) = true := by decide +kernel

theorem entered : Lift.Entry rule 18456 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 18456 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=18456) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (18456+i)) 652 (2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=18456) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 18456 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x17979
