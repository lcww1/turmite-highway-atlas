import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x20301 72 0x1000000001002003000001002003000000000000001000000000000000000000001000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 20 "" 16384 3944
#last_grid gridSmall72x20301 runSmall72x20301

namespace Small72x20301
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 64, 68, 69, 71]
def split : Second.Split 6 := ⟨0,4,3,3,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-17),.east⟩
def schedule := 0x1000000001002003000001002003000000000000001000000000000000000000001000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 64, 68, 69, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 64, 68, 69, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 3944 (start 20) gridSmall72x20301 := runSmall72x20301

theorem grid : Lift.gate 72 16 20 frame split 20726
    (Carrier.stop 72 schedule gridSmall72x20301) = true := by decide +kernel

theorem entered : Lift.Entry rule 20726 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 20726 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=20726) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (20726+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=20726) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 20726 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x20301
