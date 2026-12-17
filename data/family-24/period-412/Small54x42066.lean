import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x42066 54 0x1002000001002003004005006000000001002000000001000001000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 28 "" 16384 8215
#last_grid gridSmall54x42066 runSmall54x42066

namespace Small54x42066
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 34, 36, 38, 39, 42, 43, 50, 53]
def split : Second.Split 4 := ⟨0,1,0,1,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-19),.south⟩
def schedule := 0x1002000001002003004005006000000001002000000001000001000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 34, 36, 38, 39, 42, 43, 50, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 34, 36, 38, 39, 42, 43, 50, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 8215 (start 28) gridSmall54x42066 := runSmall54x42066

theorem grid : Lift.gate 54 13 28 frame split 42415
    (Carrier.stop 54 schedule gridSmall54x42066) = true := by decide +kernel

theorem entered : Lift.Entry rule 42415 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 42415 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=42415) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (42415+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=42415) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 42415 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x42066
