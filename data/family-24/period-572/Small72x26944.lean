import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x26944 72 0x1000001002000000000000001000000001000000001002003000000000000000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 25 "" 16384 4676
#last_grid gridSmall72x26944 runSmall72x26944

namespace Small72x26944
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 47, 49, 50, 51, 52, 53, 57, 58, 60, 61, 63, 64, 65, 66, 69, 71]
def split : Second.Split 6 := ⟨0,0,0,3,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-14),.south⟩
def schedule := 0x1000001002000000000000001000000001000000001002003000000000000000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 50, 51, 52, 53, 57, 58, 60, 61, 63, 64, 65, 66, 69, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 50, 51, 52, 53, 57, 58, 60, 61, 63, 64, 65, 66, 69, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 4676 (start 25) gridSmall72x26944 := runSmall72x26944

theorem grid : Lift.gate 72 13 25 frame split 27437
    (Carrier.stop 72 schedule gridSmall72x26944) = true := by decide +kernel

theorem entered : Lift.Entry rule 27437 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 27437 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=27437) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (27437+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=27437) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 27437 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x26944
