import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x31826 82 0x1000000000000001000001000000001002000001000000000000001000001000001000001000000001002000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 30 "" 16384 4635
#last_grid gridSmall82x31826 runSmall82x31826

namespace Small82x31826
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 54, 55, 57, 59, 61, 63, 64, 65, 66, 68, 71, 72, 74, 76, 77, 78, 79, 81]
def split : Second.Split 7 := ⟨0,3,5,4,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-22,-11),.south⟩
def schedule := 0x1000000000000001000001000000001002000001000000000000001000001000001000001000000001002000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 54, 55, 57, 59, 61, 63, 64, 65, 66, 68, 71, 72, 74, 76, 77, 78, 79, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 54, 55, 57, 59, 61, 63, 64, 65, 66, 68, 71, 72, 74, 76, 77, 78, 79, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 4635 (start 30) gridSmall82x31826 := runSmall82x31826

theorem grid : Lift.gate 82 13 30 frame split 32391
    (Carrier.stop 82 schedule gridSmall82x31826) = true := by decide +kernel

theorem entered : Lift.Entry rule 32391 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 32391 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=32391) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (32391+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=32391) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 32391 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x31826
