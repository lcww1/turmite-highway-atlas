import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x13975 72 0x7008009000001000000001002000000000001002003000000000001000001002000000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 21 "" 16384 2024
#last_grid gridSmall72x13975 runSmall72x13975

namespace Small72x13975
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 48, 49, 52, 54, 55, 56, 60, 61, 62, 65, 66, 68]
def split : Second.Split 6 := ⟨2,2,3,1,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-4),.west⟩
def schedule := 0x7008009000001000000001002000000000001002003000000000001000001002000000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 49, 52, 54, 55, 56, 60, 61, 62, 65, 66, 68]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 49, 52, 54, 55, 56, 60, 61, 62, 65, 66, 68]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 2024 (start 21) gridSmall72x13975 := runSmall72x13975

theorem grid : Lift.gate 72 27 21 frame split 14404
    (Carrier.stop 72 schedule gridSmall72x13975) = true := by decide +kernel

theorem entered : Lift.Entry rule 14404 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 14404 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=14404) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (14404+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=14404) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 14404 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x13975
