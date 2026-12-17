import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x29434 72 0x1000001000000001002003004005006000000001000000000000001000001000001002003004005006007008000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 25 "" 16384 4668
#last_grid gridSmall72x29434 runSmall72x29434

namespace Small72x29434
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 47, 49, 51, 52, 53, 54, 56, 57, 64, 65, 67, 69, 70, 71]
def split : Second.Split 6 := ⟨2,2,2,1,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,17),.north⟩
def schedule := 0x1000001000000001002003004005006000000001000000000000001000001000001002003004005006007008000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 47, 49, 51, 52, 53, 54, 56, 57, 64, 65, 67, 69, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 47, 49, 51, 52, 53, 54, 56, 57, 64, 65, 67, 69, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 4668 (start 25) gridSmall72x29434 := runSmall72x29434

theorem grid : Lift.gate 72 13 25 frame split 29871
    (Carrier.stop 72 schedule gridSmall72x29434) = true := by decide +kernel

theorem entered : Lift.Entry rule 29871 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 29871 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=29871) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (29871+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=29871) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 29871 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x29434
