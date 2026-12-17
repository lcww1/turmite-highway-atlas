import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x26574 61 0x1000001002003004005000001000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 28 "" 16384 3975
#last_grid gridSmall61x26574 runSmall61x26574

namespace Small61x26574
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 40, 47, 48, 50, 56, 58, 59, 60]
def split : Second.Split 5 := ⟨2,1,5,0,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0x1000001002003004005000001000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 40, 47, 48, 50, 56, 58, 59, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 40, 47, 48, 50, 56, 58, 59, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 3975 (start 28) gridSmall61x26574 := runSmall61x26574

theorem grid : Lift.gate 61 13 28 frame split 26695
    (Carrier.stop 61 schedule gridSmall61x26574) = true := by decide +kernel

theorem entered : Lift.Entry rule 26695 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 26695 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=26695) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (26695+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=26695) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 26695 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x26574
