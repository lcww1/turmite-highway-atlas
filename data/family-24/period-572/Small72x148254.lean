import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x148254 72 0x7008000000000001000000001000001000000001000001000000000000000001000000000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 30 "" 16384 34862
#last_grid gridSmall72x148254 runSmall72x148254

namespace Small72x148254
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 47, 48, 49, 51, 52, 53, 54, 55, 57, 59, 60, 62, 64, 65, 67, 68, 69]
def split : Second.Split 6 := ⟨2,3,3,1,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,36),.west⟩
def schedule := 0x7008000000000001000000001000001000000001000001000000000000000001000000000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 48, 49, 51, 52, 53, 54, 55, 57, 59, 60, 62, 64, 65, 67, 68, 69]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 48, 49, 51, 52, 53, 54, 55, 57, 59, 60, 62, 64, 65, 67, 68, 69]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 34862 (start 30) gridSmall72x148254 := runSmall72x148254

theorem grid : Lift.gate 72 15 30 frame split 148692
    (Carrier.stop 72 schedule gridSmall72x148254) = true := by decide +kernel

theorem entered : Lift.Entry rule 148692 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 148692 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=148692) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (148692+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=148692) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 148692 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x148254
