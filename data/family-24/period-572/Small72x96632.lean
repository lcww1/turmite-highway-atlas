import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x96632 72 0x100200000000000100200300400000100200000100000100000100200300400000100200300400500600700800900a000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 52 "" 16384 14128
#last_grid gridSmall72x96632 runSmall72x96632

namespace Small72x96632
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 49, 54, 56, 58, 61, 66, 67, 68, 71]
def split : Second.Split 6 := ⟨0,0,3,3,4,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-39,2),.south⟩
def schedule := 0x100200000000000100200300400000100200000100000100000100200300400000100200300400500600700800900a000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 49, 54, 56, 58, 61, 66, 67, 68, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 49, 54, 56, 58, 61, 66, 67, 68, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 14128 (start 52) gridSmall72x96632 := runSmall72x96632

theorem grid : Lift.gate 72 29 52 frame split 97125
    (Carrier.stop 72 schedule gridSmall72x96632) = true := by decide +kernel

theorem entered : Lift.Entry rule 97125 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 97125 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=97125) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (97125+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=97125) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 97125 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x96632
