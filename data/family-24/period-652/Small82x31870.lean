import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x31870 82 0x1002003000000000000000000001002003000000000001002000001000000000000001002000001002003004005006007008009000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 25 "" 16384 4789
#last_grid gridSmall82x31870 runSmall82x31870

namespace Small82x31870
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 53, 56, 57, 58, 59, 61, 64, 65, 66, 70, 71, 72, 73, 74, 75, 79, 80, 81]
def split : Second.Split 7 := ⟨1,1,1,3,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-15),.south⟩
def schedule := 0x1002003000000000000000000001002003000000000001002000001000000000000001002000001002003004005006007008009000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 53, 56, 57, 58, 59, 61, 64, 65, 66, 70, 71, 72, 73, 74, 75, 79, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 53, 56, 57, 58, 59, 61, 64, 65, 66, 70, 71, 72, 73, 74, 75, 79, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 4789 (start 25) gridSmall82x31870 := runSmall82x31870

theorem grid : Lift.gate 82 13 25 frame split 32079
    (Carrier.stop 82 schedule gridSmall82x31870) = true := by decide +kernel

theorem entered : Lift.Entry rule 32079 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 32079 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=32079) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (32079+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=32079) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 32079 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x31870
