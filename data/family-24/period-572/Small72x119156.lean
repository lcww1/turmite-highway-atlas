import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x119156 72 0x1000000000001000000000001002003000000001002003004000000001000000001002003004005006007008000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 53 "" 16384 21282
#last_grid gridSmall72x119156 runSmall72x119156

namespace Small72x119156
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 47, 48, 50, 51, 56, 57, 61, 62, 63, 65, 66, 67, 69, 70, 71]
def split : Second.Split 6 := ⟨2,3,4,1,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-22),.south⟩
def schedule := 0x1000000000001000000000001002003000000001002003004000000001000000001002003004005006007008000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 47, 48, 50, 51, 56, 57, 61, 62, 63, 65, 66, 67, 69, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 47, 48, 50, 51, 56, 57, 61, 62, 63, 65, 66, 67, 69, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 21282 (start 53) gridSmall72x119156 := runSmall72x119156

theorem grid : Lift.gate 72 13 53 frame split 119597
    (Carrier.stop 72 schedule gridSmall72x119156) = true := by decide +kernel

theorem entered : Lift.Entry rule 119597 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 119597 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=119597) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (119597+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=119597) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 119597 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x119156
