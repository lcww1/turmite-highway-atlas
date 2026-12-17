import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x33025 72 0x1002000001000001000001000001002000000001000001002003000000001002003004005000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 23 "" 16384 4799
#last_grid gridSmall72x33025 runSmall72x33025

namespace Small72x33025
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 51, 52, 56, 58, 59, 62, 64, 66, 68, 71]
def split : Second.Split 6 := ⟨3,3,6,0,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,-2),.east⟩
def schedule := 0x1002000001000001000001000001002000000001000001002003000000001002003004005000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 51, 52, 56, 58, 59, 62, 64, 66, 68, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 51, 52, 56, 58, 59, 62, 64, 66, 68, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 4799 (start 23) gridSmall72x33025 := runSmall72x33025

theorem grid : Lift.gate 72 27 23 frame split 33188
    (Carrier.stop 72 schedule gridSmall72x33025) = true := by decide +kernel

theorem entered : Lift.Entry rule 33188 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 33188 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=33188) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (33188+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=33188) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 33188 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x33025
