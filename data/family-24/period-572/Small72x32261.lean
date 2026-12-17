import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x32261 72 0x1002000000001002003000000000000000000001000000001002000000001002003000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 19 "" 16384 5824
#last_grid gridSmall72x32261 runSmall72x32261

namespace Small72x32261
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 47, 51, 52, 55, 56, 58, 59, 60, 61, 62, 63, 67, 68, 71]
def split : Second.Split 6 := ⟨3,2,4,0,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,11),.north⟩
def schedule := 0x1002000000001002003000000000000000000001000000001002000000001002003000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 51, 52, 55, 56, 58, 59, 60, 61, 62, 63, 67, 68, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 51, 52, 55, 56, 58, 59, 60, 61, 62, 63, 67, 68, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 5824 (start 19) gridSmall72x32261 := runSmall72x32261

theorem grid : Lift.gate 72 22 19 frame split 32683
    (Carrier.stop 72 schedule gridSmall72x32261) = true := by decide +kernel

theorem entered : Lift.Entry rule 32683 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 32683 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=32683) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (32683+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=32683) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 32683 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x32261
