import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x17016 82 0x1000000001000000001002000001000001000001002003004000000001002003000000000000000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 18 "" 16384 2826
#last_grid gridSmall82x17016 runSmall82x17016

namespace Small82x17016
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 56, 57, 58, 62, 63, 68, 70, 72, 75, 76, 78, 79, 81]
def split : Second.Split 7 := ⟨3,1,5,1,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0x1000000001000000001002000001000001000001002003004000000001002003000000000000000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 56, 57, 58, 62, 63, 68, 70, 72, 75, 76, 78, 79, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 56, 57, 58, 62, 63, 68, 70, 72, 75, 76, 78, 79, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 2826 (start 18) gridSmall82x17016 := runSmall82x17016

theorem grid : Lift.gate 82 16 18 frame split 17509
    (Carrier.stop 82 schedule gridSmall82x17016) = true := by decide +kernel

theorem entered : Lift.Entry rule 17509 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 17509 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=17509) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (17509+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=17509) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 17509 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x17016
