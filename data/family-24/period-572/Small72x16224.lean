import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x16224 72 0x7008009000000001000001002003000001000000000001002003004005000001002000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 19 "" 16384 2423
#last_grid gridSmall72x16224 runSmall72x16224

namespace Small72x16224
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 48, 51, 57, 58, 59, 61, 65, 67, 68]
def split : Second.Split 6 := ⟨0,4,1,3,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,10),.north⟩
def schedule := 0x7008009000000001000001002003000001000000000001002003004005000001002000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 51, 57, 58, 59, 61, 65, 67, 68]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 51, 57, 58, 59, 61, 65, 67, 68]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 2423 (start 19) gridSmall72x16224 := runSmall72x16224

theorem grid : Lift.gate 72 15 19 frame split 16649
    (Carrier.stop 72 schedule gridSmall72x16224) = true := by decide +kernel

theorem entered : Lift.Entry rule 16649 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 16649 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=16649) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (16649+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=16649) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 16649 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x16224
