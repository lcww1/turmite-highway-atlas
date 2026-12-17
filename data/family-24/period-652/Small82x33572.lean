import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x33572 82 0x8000000001002003004000001002003004000001002003000001000000000000000000001002003000001000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 30 "" 16384 4402
#last_grid gridSmall82x33572 runSmall82x33572

namespace Small82x33572
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 52, 54, 58, 59, 60, 61, 62, 63, 65, 69, 74, 79, 80]
def split : Second.Split 7 := ⟨0,1,6,4,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,19),.north⟩
def schedule := 0x8000000001002003004000001002003004000001002003000001000000000000000000001002003000001000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 54, 58, 59, 60, 61, 62, 63, 65, 69, 74, 79, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 54, 58, 59, 60, 61, 62, 63, 65, 69, 74, 79, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 4402 (start 30) gridSmall82x33572 := runSmall82x33572

theorem grid : Lift.gate 82 14 30 frame split 33715
    (Carrier.stop 82 schedule gridSmall82x33572) = true := by decide +kernel

theorem entered : Lift.Entry rule 33715 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 33715 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=33715) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (33715+i)) 652 (2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=33715) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 33715 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x33572
