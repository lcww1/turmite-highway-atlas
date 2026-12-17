import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x20223 72 0x1000000001000001002003004005000000001000000000001002000001002003004005006000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 23 "" 16384 2635
#last_grid gridSmall72x20223 runSmall72x20223

namespace Small72x20223
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 52, 55, 56, 57, 59, 60, 66, 68, 69, 71]
def split : Second.Split 6 := ⟨3,4,1,0,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-1),.south⟩
def schedule := 0x1000000001000001002003004005000000001000000000001002000001002003004005006000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 52, 55, 56, 57, 59, 60, 66, 68, 69, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 52, 55, 56, 57, 59, 60, 66, 68, 69, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 2635 (start 23) gridSmall72x20223 := runSmall72x20223

theorem grid : Lift.gate 72 21 23 frame split 20635
    (Carrier.stop 72 schedule gridSmall72x20223) = true := by decide +kernel

theorem entered : Lift.Entry rule 20635 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 20635 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=20635) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (20635+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=20635) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 20635 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x20223
