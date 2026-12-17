import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x23110 82 0x1000000001000001002003000001000001002000000000001002003000001002003000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 17 "" 16384 2971
#last_grid gridSmall82x23110 runSmall82x23110

namespace Small82x23110
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 57, 61, 62, 63, 66, 68, 72, 74, 75, 77, 78, 79, 80, 81]
def split : Second.Split 7 := ⟨2,1,7,2,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1000000001000001002003000001000001002000000000001002003000001002003000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 57, 61, 62, 63, 66, 68, 72, 74, 75, 77, 78, 79, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 57, 61, 62, 63, 66, 68, 72, 74, 75, 77, 78, 79, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 2971 (start 17) gridSmall82x23110 := runSmall82x23110

theorem grid : Lift.gate 82 13 17 frame split 23611
    (Carrier.stop 82 schedule gridSmall82x23110) = true := by decide +kernel

theorem entered : Lift.Entry rule 23611 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 23611 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=23611) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (23611+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=23611) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 23611 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x23110
