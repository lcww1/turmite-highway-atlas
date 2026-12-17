import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x420276 54 0x5006000000001002003004005000001002000001002003004000001002000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 86 "" 16384 78362
#last_grid gridSmall54x420276 runSmall54x420276

namespace Small54x420276
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 33, 36, 41, 44, 50, 51]
def split : Second.Split 4 := ⟨0,1,2,1,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-79,-56),.south⟩
def schedule := 0x5006000000001002003004005000001002000001002003004000001002000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 33, 36, 41, 44, 50, 51]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 33, 36, 41, 44, 50, 51]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 78362 (start 86) gridSmall54x420276 := runSmall54x420276

theorem grid : Lift.gate 54 22 86 frame split 420605
    (Carrier.stop 54 schedule gridSmall54x420276) = true := by decide +kernel

theorem entered : Lift.Entry rule 420605 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 420605 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=420605) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (420605+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=420605) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 420605 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x420276
