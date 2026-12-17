import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x53104 54 0x5000000000001002003000001000000000001002003000001002000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 23 "" 16384 10564
#last_grid gridSmall54x53104 runSmall54x53104

namespace Small54x53104
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 33, 35, 38, 42, 43, 44, 46, 50, 51, 52]
def split : Second.Split 4 := ⟨0,0,4,1,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-14),.south⟩
def schedule := 0x5000000000001002003000001000000000001002003000001002000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 33, 35, 38, 42, 43, 44, 46, 50, 51, 52]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 33, 35, 38, 42, 43, 44, 46, 50, 51, 52]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 10564 (start 23) gridSmall54x53104 := runSmall54x53104

theorem grid : Lift.gate 54 18 23 frame split 53453
    (Carrier.stop 54 schedule gridSmall54x53104) = true := by decide +kernel

theorem entered : Lift.Entry rule 53453 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 53453 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=53453) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (53453+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=53453) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 53453 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x53104
