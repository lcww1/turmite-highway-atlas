import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x48023 72 0x7000000001002000001002003000001000000000001002003000001000001002003004000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 26 "" 16384 6553
#last_grid gridSmall72x48023 runSmall72x48023

namespace Small72x48023
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 47, 52, 54, 58, 59, 60, 62, 66, 69, 70]
def split : Second.Split 6 := ⟨0,2,2,3,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,-34),.east⟩
def schedule := 0x7000000001002000001002003000001000000000001002003000001000001002003004000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 52, 54, 58, 59, 60, 62, 66, 69, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 52, 54, 58, 59, 60, 62, 66, 69, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 6553 (start 26) gridSmall72x48023 := runSmall72x48023

theorem grid : Lift.gate 72 15 26 frame split 48516
    (Carrier.stop 72 schedule gridSmall72x48023) = true := by decide +kernel

theorem entered : Lift.Entry rule 48516 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 48516 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=48516) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (48516+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=48516) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 48516 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x48023
