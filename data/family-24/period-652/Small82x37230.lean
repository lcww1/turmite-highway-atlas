import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x37230 82 0x1002000000000000001000001002003000001002003000001000001002003000000001000000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 26 "" 16384 5635
#last_grid gridSmall82x37230 runSmall82x37230

namespace Small82x37230
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 55, 56, 58, 59, 63, 65, 69, 73, 75, 76, 77, 78, 81]
def split : Second.Split 7 := ⟨1,3,2,3,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-13),.south⟩
def schedule := 0x1002000000000000001000001002003000001002003000001000001002003000000001000000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 56, 58, 59, 63, 65, 69, 73, 75, 76, 77, 78, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 56, 58, 59, 63, 65, 69, 73, 75, 76, 77, 78, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 5635 (start 26) gridSmall82x37230 := runSmall82x37230

theorem grid : Lift.gate 82 13 26 frame split 37723
    (Carrier.stop 82 schedule gridSmall82x37230) = true := by decide +kernel

theorem entered : Lift.Entry rule 37723 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 37723 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=37723) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (37723+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=37723) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 37723 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x37230
