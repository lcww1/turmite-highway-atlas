import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x64895 72 0x7000000000001002003004005000000001002003000001000001002003004000000000000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 40 "" 16384 10763
#last_grid gridSmall72x64895 runSmall72x64895

namespace Small72x64895
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 47, 48, 49, 50, 55, 57, 61, 62, 68, 69, 70]
def split : Second.Split 6 := ⟨0,3,4,3,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,-6),.east⟩
def schedule := 0x7000000000001002003004005000000001002003000001000001002003004000000000000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 48, 49, 50, 55, 57, 61, 62, 68, 69, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 48, 49, 50, 55, 57, 61, 62, 68, 69, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 10763 (start 40) gridSmall72x64895 := runSmall72x64895

theorem grid : Lift.gate 72 33 40 frame split 65328
    (Carrier.stop 72 schedule gridSmall72x64895) = true := by decide +kernel

theorem entered : Lift.Entry rule 65328 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 65328 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=65328) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (65328+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=65328) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 65328 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x64895
