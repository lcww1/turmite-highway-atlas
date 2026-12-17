import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x16916 72 0x1000001000001002000001000000000000001002000000001000000001002003004000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 17 "" 16384 2448
#last_grid gridSmall72x16916 runSmall72x16916

namespace Small72x16916
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 47, 52, 53, 55, 56, 59, 60, 61, 62, 64, 67, 69, 71]
def split : Second.Split 6 := ⟨3,2,0,0,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-20),.south⟩
def schedule := 0x1000001000001002000001000000000000001002000000001000000001002003004000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 52, 53, 55, 56, 59, 60, 61, 62, 64, 67, 69, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 52, 53, 55, 56, 59, 60, 61, 62, 64, 67, 69, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 2448 (start 17) gridSmall72x16916 := runSmall72x16916

theorem grid : Lift.gate 72 13 17 frame split 17333
    (Carrier.stop 72 schedule gridSmall72x16916) = true := by decide +kernel

theorem entered : Lift.Entry rule 17333 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 17333 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=17333) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (17333+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=17333) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 17333 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x16916
