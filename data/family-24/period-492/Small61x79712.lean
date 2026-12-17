import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x79712 61 0x1000000000000001000000000001002003000001002000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 40 "" 16384 16045
#last_grid gridSmall61x79712 runSmall61x79712

namespace Small61x79712
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 39, 42, 43, 46, 50, 51, 52, 54, 55, 56, 57, 59, 60]
def split : Second.Split 5 := ⟨0,1,2,2,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-35,-15),.west⟩
def schedule := 0x1000000000000001000000000001002003000001002000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 46, 50, 51, 52, 54, 55, 56, 57, 59, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 46, 50, 51, 52, 54, 55, 56, 57, 59, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 16045 (start 40) gridSmall61x79712 := runSmall61x79712

theorem grid : Lift.gate 61 49 40 frame split 80094
    (Carrier.stop 61 schedule gridSmall61x79712) = true := by decide +kernel

theorem entered : Lift.Entry rule 80094 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 80094 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=80094) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (80094+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=80094) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 80094 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x79712
