import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x62855 72 0x7000001002000001002003000000001002003004005000001002000001000001000001002000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 35 "" 16384 8544
#last_grid gridSmall72x62855 runSmall72x62855

namespace Small72x62855
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 49, 51, 53, 56, 62, 63, 67, 70]
def split : Second.Split 6 := ⟨1,2,5,2,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-33),.east⟩
def schedule := 0x7000001002000001002003000000001002003004005000001002000001000001000001002000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 49, 51, 53, 56, 62, 63, 67, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 49, 51, 53, 56, 62, 63, 67, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 8544 (start 35) gridSmall72x62855 := runSmall72x62855

theorem grid : Lift.gate 72 15 35 frame split 63286
    (Carrier.stop 72 schedule gridSmall72x62855) = true := by decide +kernel

theorem entered : Lift.Entry rule 63286 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 63286 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=63286) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (63286+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=63286) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 63286 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x62855
