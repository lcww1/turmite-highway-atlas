import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x19891 72 0x7000000001000000000001000000000000001002000001000000000001000000000001000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 17 "" 16384 3818
#last_grid gridSmall72x19891 runSmall72x19891

namespace Small72x19891
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 60, 61, 62, 63, 65, 66, 67, 69, 70]
def split : Second.Split 6 := ⟨1,1,0,2,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-19),.east⟩
def schedule := 0x7000000001000000000001000000000000001002000001000000000001000000000001000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 60, 61, 62, 63, 65, 66, 67, 69, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 49, 50, 51, 53, 54, 55, 57, 60, 61, 62, 63, 65, 66, 67, 69, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 3818 (start 17) gridSmall72x19891 := runSmall72x19891

theorem grid : Lift.gate 72 15 17 frame split 20354
    (Carrier.stop 72 schedule gridSmall72x19891) = true := by decide +kernel

theorem entered : Lift.Entry rule 20354 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 20354 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=20354) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (20354+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=20354) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 20354 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x19891
