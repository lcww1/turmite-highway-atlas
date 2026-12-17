import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x54729 54 0x5000001000000001002000000000000000001000000000000000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 30 "" 16384 13250
#last_grid gridSmall54x54729 runSmall54x54729

namespace Small54x54729
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 49, 50, 52]
def split : Second.Split 4 := ⟨0,2,2,1,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-20),.south⟩
def schedule := 0x5000001000000001002000000000000000001000000000000000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 49, 50, 52]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 49, 50, 52]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 13250 (start 30) gridSmall54x54729 := runSmall54x54729

theorem grid : Lift.gate 54 13 30 frame split 55033
    (Carrier.stop 54 schedule gridSmall54x54729) = true := by decide +kernel

theorem entered : Lift.Entry rule 55033 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 55033 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=55033) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (55033+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=55033) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 55033 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x54729
