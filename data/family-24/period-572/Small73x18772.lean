import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall73x18772 73 0x7008000001002003004000001000001002000000001000000001002003004005000001002003000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 15 "" 16384 2491
#last_grid gridSmall73x18772 runSmall73x18772

namespace Small73x18772
def rule := Lift.literal 72 [6, 14, 22, 30, 38, 46, 50, 56, 57, 59, 60, 63, 65, 70]
def split : Second.Split 6 := ⟨1,1,3,2,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,4),.north⟩
def schedule := 0x7008000001002003004000001000001002000000001000000001002003004005000001002003000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 73 schedule :=
  Lift.checked (k:=72) (rs:=[6, 14, 22, 30, 38, 46, 50, 56, 57, 59, 60, 63, 65, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=72) (rs:=[6, 14, 22, 30, 38, 46, 50, 56, 57, 59, 60, 63, 65, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 73 schedule 2491 (start 15) gridSmall73x18772 := runSmall73x18772

theorem grid : Lift.gate 73 19 15 frame split 19237
    (Carrier.stop 73 schedule gridSmall73x18772) = true := by decide +kernel

theorem entered : Lift.Entry rule 19237 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 19237 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=19237) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (19237+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=19237) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 19237 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small73x18772
