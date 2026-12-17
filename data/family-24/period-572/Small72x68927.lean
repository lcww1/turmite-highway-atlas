import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x68927 72 0x100200000100000100200000000100200300000000000100200000000000000100200300400500600700800900a000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 33 "" 16384 10128
#last_grid gridSmall72x68927 runSmall72x68927

namespace Small72x68927
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 49, 50, 51, 52, 55, 56, 57, 61, 62, 65, 67, 70, 71]
def split : Second.Split 6 := ⟨0,1,2,3,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-28,-26),.west⟩
def schedule := 0x100200000100000100200000000100200300000000000100200000000000000100200300400500600700800900a000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 49, 50, 51, 52, 55, 56, 57, 61, 62, 65, 67, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 49, 50, 51, 52, 55, 56, 57, 61, 62, 65, 67, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 10128 (start 33) gridSmall72x68927 := runSmall72x68927

theorem grid : Lift.gate 72 58 33 frame split 69400
    (Carrier.stop 72 schedule gridSmall72x68927) = true := by decide +kernel

theorem entered : Lift.Entry rule 69400 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 69400 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=69400) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (69400+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=69400) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 69400 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x68927
