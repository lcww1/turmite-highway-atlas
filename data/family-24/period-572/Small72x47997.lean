import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x47997 72 0x1002003004000000001000001002003004000000001002003000000000001000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 24 "" 16384 8157
#last_grid gridSmall72x47997 runSmall72x47997

namespace Small72x47997
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 47, 49, 50, 51, 55, 56, 61, 63, 64, 69, 70, 71]
def split : Second.Split 6 := ⟨1,0,1,2,4,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(6,-26),.east⟩
def schedule := 0x1002003004000000001000001002003004000000001002003000000000001000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 49, 50, 51, 55, 56, 61, 63, 64, 69, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 49, 50, 51, 55, 56, 61, 63, 64, 69, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 8157 (start 24) gridSmall72x47997 := runSmall72x47997

theorem grid : Lift.gate 72 18 24 frame split 48536
    (Carrier.stop 72 schedule gridSmall72x47997) = true := by decide +kernel

theorem entered : Lift.Entry rule 48536 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 48536 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=48536) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (48536+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=48536) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 48536 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x47997
