import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x46207 72 0x1002000000000000001002000000001000001000000000001000001000001002000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 23 "" 16384 7528
#last_grid gridSmall72x46207 runSmall72x46207

namespace Small72x46207
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 47, 50, 52, 54, 55, 56, 58, 60, 61, 64, 65, 66, 67, 70, 71]
def split : Second.Split 6 := ⟨0,2,5,3,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,28),.west⟩
def schedule := 0x1002000000000000001002000000001000001000000000001000001000001002000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 50, 52, 54, 55, 56, 58, 60, 61, 64, 65, 66, 67, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 50, 52, 54, 55, 56, 58, 60, 61, 64, 65, 66, 67, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 7528 (start 23) gridSmall72x46207 := runSmall72x46207

theorem grid : Lift.gate 72 15 23 frame split 46700
    (Carrier.stop 72 schedule gridSmall72x46207) = true := by decide +kernel

theorem entered : Lift.Entry rule 46700 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 46700 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=46700) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (46700+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=46700) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 46700 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x46207
