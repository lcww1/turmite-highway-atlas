import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x71675 54 0x1002003004000000001002000000001002000001000000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 33 "" 16384 15564
#last_grid gridSmall54x71675 runSmall54x71675

namespace Small54x71675
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 34, 35, 36, 38, 41, 42, 45, 46, 51, 52, 53]
def split : Second.Split 4 := ⟨0,1,1,1,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-26,2),.west⟩
def schedule := 0x1002003004000000001002000000001002000001000000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 34, 35, 36, 38, 41, 42, 45, 46, 51, 52, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 34, 35, 36, 38, 41, 42, 45, 46, 51, 52, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 15564 (start 33) gridSmall54x71675 := runSmall54x71675

theorem grid : Lift.gate 54 37 33 frame split 71996
    (Carrier.stop 54 schedule gridSmall54x71675) = true := by decide +kernel

theorem entered : Lift.Entry rule 71996 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 71996 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=71996) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (71996+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=71996) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 71996 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x71675
