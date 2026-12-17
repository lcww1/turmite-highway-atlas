import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x11102 72 0x700800900a00b000001000001002003004005006000001002000001002003004005000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 17 "" 16384 1323
#last_grid gridSmall72x11102 runSmall72x11102

namespace Small72x11102
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 48, 54, 57, 64, 66]
def split : Second.Split 6 := ⟨0,2,0,3,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0x700800900a00b000001000001002003004005006000001002000001002003004005000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 48, 54, 57, 64, 66]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 48, 54, 57, 64, 66]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 1323 (start 17) gridSmall72x11102 := runSmall72x11102

theorem grid : Lift.gate 72 13 17 frame split 11595
    (Carrier.stop 72 schedule gridSmall72x11102) = true := by decide +kernel

theorem entered : Lift.Entry rule 11595 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 11595 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=11595) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (11595+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=11595) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 11595 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x11102
