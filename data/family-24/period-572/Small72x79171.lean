import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x79171 72 0x700000000100000000000000100200300000000000000000100200000000000000100200300400500600700800900a00b000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 29 "" 16384 14002
#last_grid gridSmall72x79171 runSmall72x79171

namespace Small72x79171
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 50, 51, 52, 53, 56, 57, 58, 59, 60, 64, 65, 66, 67, 69, 70]
def split : Second.Split 6 := ⟨1,0,0,2,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,12),.west⟩
def schedule := 0x700000000100000000000000100200300000000000000000100200000000000000100200300400500600700800900a00b000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 50, 51, 52, 53, 56, 57, 58, 59, 60, 64, 65, 66, 67, 69, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 50, 51, 52, 53, 56, 57, 58, 59, 60, 64, 65, 66, 67, 69, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 14002 (start 29) gridSmall72x79171 := runSmall72x79171

theorem grid : Lift.gate 72 35 29 frame split 79640
    (Carrier.stop 72 schedule gridSmall72x79171) = true := by decide +kernel

theorem entered : Lift.Entry rule 79640 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 79640 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=79640) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (79640+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=79640) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 79640 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x79171
