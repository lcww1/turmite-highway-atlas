import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x28241 61 0x1002000001000001000001002000000000001000000000001000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 25 "" 16384 4823
#last_grid gridSmall61x28241 runSmall61x28241

namespace Small61x28241
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 39, 42, 44, 45, 46, 48, 49, 50, 53, 55, 57, 60]
def split : Second.Split 5 := ⟨0,0,2,2,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-17),.south⟩
def schedule := 0x1002000001000001000001002000000000001000000000001000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 42, 44, 45, 46, 48, 49, 50, 53, 55, 57, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 42, 44, 45, 46, 48, 49, 50, 53, 55, 57, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 4823 (start 25) gridSmall61x28241 := runSmall61x28241

theorem grid : Lift.gate 61 14 25 frame split 28427
    (Carrier.stop 61 schedule gridSmall61x28241) = true := by decide +kernel

theorem entered : Lift.Entry rule 28427 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 28427 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=28427) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (28427+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=28427) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 28427 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x28241
