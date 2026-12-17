import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x33506 72 0x7008009000001002003004005006000000001002000000001002000001000001000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 20 "" 16384 5265
#last_grid gridSmall72x33506 runSmall72x33506

namespace Small72x33506
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 47, 49, 51, 53, 56, 57, 60, 61, 68]
def split : Second.Split 6 := ⟨0,4,2,3,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-13),.south⟩
def schedule := 0x7008009000001002003004005006000000001002000000001002000001000001000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 51, 53, 56, 57, 60, 61, 68]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 51, 53, 56, 57, 60, 61, 68]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 5265 (start 20) gridSmall72x33506 := runSmall72x33506

theorem grid : Lift.gate 72 19 20 frame split 33999
    (Carrier.stop 72 schedule gridSmall72x33506) = true := by decide +kernel

theorem entered : Lift.Entry rule 33999 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 33999 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=33999) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (33999+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=33999) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 33999 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x33506
