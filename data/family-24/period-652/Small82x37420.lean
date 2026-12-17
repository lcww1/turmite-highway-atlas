import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x37420 82 0x8000000001000000001000000000000000000001002003000001000001002000001002000001000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 20 "" 16384 5668
#last_grid gridSmall82x37420 runSmall82x37420

namespace Small82x37420
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 55, 57, 60, 63, 65, 69, 70, 71, 72, 73, 74, 76, 77, 79, 80]
def split : Second.Split 7 := ⟨2,3,3,2,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-18),.south⟩
def schedule := 0x8000000001000000001000000000000000000001002003000001000001002000001002000001000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 57, 60, 63, 65, 69, 70, 71, 72, 73, 74, 76, 77, 79, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 57, 60, 63, 65, 69, 70, 71, 72, 73, 74, 76, 77, 79, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 5668 (start 20) gridSmall82x37420 := runSmall82x37420

theorem grid : Lift.gate 82 18 20 frame split 37905
    (Carrier.stop 82 schedule gridSmall82x37420) = true := by decide +kernel

theorem entered : Lift.Entry rule 37905 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 37905 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=37905) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (37905+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=37905) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 37905 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x37420
