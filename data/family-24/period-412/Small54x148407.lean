import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x148407 54 0x1000000000000001002003004005000000001000000000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 39 "" 16384 39138
#last_grid gridSmall54x148407 runSmall54x148407

namespace Small54x148407
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 39, 40, 46, 47, 48, 49, 51, 52, 53]
def split : Second.Split 4 := ⟨0,1,3,1,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-34,12),.west⟩
def schedule := 0x1000000000000001002003004005000000001000000000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 39, 40, 46, 47, 48, 49, 51, 52, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 39, 40, 46, 47, 48, 49, 51, 52, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 39138 (start 39) gridSmall54x148407 := runSmall54x148407

theorem grid : Lift.gate 54 41 39 frame split 148720
    (Carrier.stop 54 schedule gridSmall54x148407) = true := by decide +kernel

theorem entered : Lift.Entry rule 148720 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 148720 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=148720) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (148720+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=148720) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 148720 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x148407
