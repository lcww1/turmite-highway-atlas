import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x25398 72 0x1002003004005006000000001002003000000001002003004005000001002003000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 36 "" 16384 3014
#last_grid gridSmall72x25398 runSmall72x25398

namespace Small72x25398
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 50, 56, 57, 61, 62, 69, 70, 71]
def split : Second.Split 6 := ⟨3,2,5,0,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,31),.north⟩
def schedule := 0x1002003004005006000000001002003000000001002003004005000001002003000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 50, 56, 57, 61, 62, 69, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 50, 56, 57, 61, 62, 69, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 3014 (start 36) gridSmall72x25398 := runSmall72x25398

theorem grid : Lift.gate 72 13 36 frame split 25815
    (Carrier.stop 72 schedule gridSmall72x25398) = true := by decide +kernel

theorem entered : Lift.Entry rule 25815 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 25815 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=25815) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (25815+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=25815) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 25815 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x25398
