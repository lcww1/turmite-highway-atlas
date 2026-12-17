import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x19377 72 0x7000000001002000000000001000001000000001000000000001000000000001002000000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 17 "" 16384 2940
#last_grid gridSmall72x19377 runSmall72x19377

namespace Small72x19377
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 47, 48, 51, 52, 53, 55, 56, 57, 59, 60, 62, 64, 65, 66, 69, 70]
def split : Second.Split 6 := ⟨0,2,0,3,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(2,22),.west⟩
def schedule := 0x7000000001002000000000001000001000000001000000000001000000000001002000000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 48, 51, 52, 53, 55, 56, 57, 59, 60, 62, 64, 65, 66, 69, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 48, 51, 52, 53, 55, 56, 57, 59, 60, 62, 64, 65, 66, 69, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 2940 (start 17) gridSmall72x19377 := runSmall72x19377

theorem grid : Lift.gate 72 15 17 frame split 19840
    (Carrier.stop 72 schedule gridSmall72x19377) = true := by decide +kernel

theorem entered : Lift.Entry rule 19840 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 19840 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=19840) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (19840+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=19840) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 19840 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x19377
