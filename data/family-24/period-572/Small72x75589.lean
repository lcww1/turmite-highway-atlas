import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x75589 72 0x7008000000000000000001002000000001000001000001002003000000001002000000000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 26 "" 16384 13996
#last_grid gridSmall72x75589 runSmall72x75589

namespace Small72x75589
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 47, 48, 49, 52, 53, 57, 59, 61, 62, 65, 66, 67, 68, 69]
def split : Second.Split 6 := ⟨0,3,6,3,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-13),.east⟩
def schedule := 0x7008000000000000000001002000000001000001000001002003000000001002000000000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 48, 49, 52, 53, 57, 59, 61, 62, 65, 66, 67, 68, 69]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 48, 49, 52, 53, 57, 59, 61, 62, 65, 66, 67, 68, 69]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 13996 (start 26) gridSmall72x75589 := runSmall72x75589

theorem grid : Lift.gate 72 23 26 frame split 76022
    (Carrier.stop 72 schedule gridSmall72x75589) = true := by decide +kernel

theorem entered : Lift.Entry rule 76022 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 76022 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=76022) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (76022+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=76022) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 76022 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x75589
