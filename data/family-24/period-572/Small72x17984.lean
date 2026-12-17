import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x17984 72 0x100000100000100200000000100000100000000000000100000000100200300000100200300400500600700800900a000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 21 "" 16384 2584
#last_grid gridSmall72x17984 runSmall72x17984

namespace Small72x17984
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 49, 53, 54, 56, 57, 58, 59, 61, 63, 64, 67, 69, 71]
def split : Second.Split 6 := ⟨3,4,2,0,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,17),.north⟩
def schedule := 0x100000100000100200000000100000100000000000000100000000100200300000100200300400500600700800900a000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 49, 53, 54, 56, 57, 58, 59, 61, 63, 64, 67, 69, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 49, 53, 54, 56, 57, 58, 59, 61, 63, 64, 67, 69, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 2584 (start 21) gridSmall72x17984 := runSmall72x17984

theorem grid : Lift.gate 72 13 21 frame split 18383
    (Carrier.stop 72 schedule gridSmall72x17984) = true := by decide +kernel

theorem entered : Lift.Entry rule 18383 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 18383 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=18383) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (18383+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=18383) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 18383 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x17984
