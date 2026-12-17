import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x29720 82 0x800000100000000000000000100000100000000000000100000000000100000000100200000100200000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 24 "" 16384 4422
#last_grid gridSmall82x29720 runSmall82x29720

namespace Small82x29720
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 54, 57, 60, 61, 63, 64, 65, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 80]
def split : Second.Split 7 := ⟨2,3,4,2,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-20),.south⟩
def schedule := 0x800000100000000000000000100000100000000000000100000000000100000000100200000100200000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 54, 57, 60, 61, 63, 64, 65, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 54, 57, 60, 61, 63, 64, 65, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 4422 (start 24) gridSmall82x29720 := runSmall82x29720

theorem grid : Lift.gate 82 13 24 frame split 30241
    (Carrier.stop 82 schedule gridSmall82x29720) = true := by decide +kernel

theorem entered : Lift.Entry rule 30241 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 30241 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=30241) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (30241+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=30241) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 30241 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x29720
