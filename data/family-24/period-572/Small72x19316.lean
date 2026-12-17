import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x19316 72 0x1000000001002003000000000001002000001000000001000000000001002003004000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 27 "" 16384 3149
#last_grid gridSmall72x19316 runSmall72x19316

namespace Small72x19316
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 47, 52, 53, 54, 56, 57, 59, 62, 63, 64, 68, 69, 71]
def split : Second.Split 6 := ⟨3,0,0,0,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-15),.south⟩
def schedule := 0x1000000001002003000000000001002000001000000001000000000001002003004000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 52, 53, 54, 56, 57, 59, 62, 63, 64, 68, 69, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 52, 53, 54, 56, 57, 59, 62, 63, 64, 68, 69, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 3149 (start 27) gridSmall72x19316 := runSmall72x19316

theorem grid : Lift.gate 72 13 27 frame split 19483
    (Carrier.stop 72 schedule gridSmall72x19316) = true := by decide +kernel

theorem entered : Lift.Entry rule 19483 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 19483 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=19483) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (19483+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=19483) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 19483 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x19316
