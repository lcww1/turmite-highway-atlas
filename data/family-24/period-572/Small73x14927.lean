import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall73x14927 73 0x1000000000000001002000001000001000000000001000001002000000001000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 17 "" 16384 1963
#last_grid gridSmall73x14927 runSmall73x14927

namespace Small73x14927
def rule := Lift.literal 72 [6, 14, 22, 30, 38, 46, 47, 49, 50, 53, 55, 56, 57, 59, 61, 64, 65, 66, 67, 69, 70, 71, 72]
def split : Second.Split 6 := ⟨0,0,2,3,4,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0x1000000000000001002000001000001000000000001000001002000000001000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 73 schedule :=
  Lift.checked (k:=72) (rs:=[6, 14, 22, 30, 38, 46, 47, 49, 50, 53, 55, 56, 57, 59, 61, 64, 65, 66, 67, 69, 70, 71, 72]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=72) (rs:=[6, 14, 22, 30, 38, 46, 47, 49, 50, 53, 55, 56, 57, 59, 61, 64, 65, 66, 67, 69, 70, 71, 72]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 73 schedule 1963 (start 17) gridSmall73x14927 := runSmall73x14927

theorem grid : Lift.gate 73 14 17 frame split 15107
    (Carrier.stop 73 schedule gridSmall73x14927) = true := by decide +kernel

theorem entered : Lift.Entry rule 15107 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 15107 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=15107) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (15107+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=15107) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 15107 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small73x14927
