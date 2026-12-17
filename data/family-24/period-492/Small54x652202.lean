import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x652202 54 0x1002000000001002000000000000000001000000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 83 "" 16384 203113
#last_grid gridSmall54x652202 runSmall54x652202

namespace Small54x652202
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 34, 35, 36, 38, 39, 40, 41, 42, 45, 46, 49, 50, 51, 52, 53]
def split : Second.Split 4 := ⟨0,2,3,1,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-76,-1),.south⟩
def schedule := 0x1002000000001002000000000000000001000000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 34, 35, 36, 38, 39, 40, 41, 42, 45, 46, 49, 50, 51, 52, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 34, 35, 36, 38, 39, 40, 41, 42, 45, 46, 49, 50, 51, 52, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 203113 (start 83) gridSmall54x652202 := runSmall54x652202

theorem grid : Lift.gate 54 77 83 frame split 652551
    (Carrier.stop 54 schedule gridSmall54x652202) = true := by decide +kernel

theorem entered : Lift.Entry rule 652551 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 652551 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=652551) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (652551+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=652551) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 652551 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x652202
