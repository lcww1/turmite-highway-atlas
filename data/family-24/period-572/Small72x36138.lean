import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x36138 72 0x7000001002000001000001002003004000001000001000000001002000001000000001002000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 28 "" 16384 5813
#last_grid gridSmall72x36138 runSmall72x36138

namespace Small72x36138
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 49, 50, 52, 55, 56, 58, 60, 65, 67, 70]
def split : Second.Split 6 := ⟨0,0,6,3,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-22,-3),.south⟩
def schedule := 0x7000001002000001000001002003004000001000001000000001002000001000000001002000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 49, 50, 52, 55, 56, 58, 60, 65, 67, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 49, 50, 52, 55, 56, 58, 60, 65, 67, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 5813 (start 28) gridSmall72x36138 := runSmall72x36138

theorem grid : Lift.gate 72 21 28 frame split 36631
    (Carrier.stop 72 schedule gridSmall72x36138) = true := by decide +kernel

theorem entered : Lift.Entry rule 36631 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 36631 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=36631) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (36631+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=36631) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 36631 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x36138
