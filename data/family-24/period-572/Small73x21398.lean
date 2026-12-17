import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall73x21398 73 0x7008000000000000000001002003004000001002003004000001000000001002003000000000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 21 "" 16384 3005
#last_grid gridSmall73x21398 runSmall73x21398

namespace Small73x21398
def rule := Lift.literal 72 [6, 14, 22, 30, 38, 46, 47, 48, 49, 53, 54, 56, 61, 66, 67, 68, 69, 70]
def split : Second.Split 6 := ⟨2,4,5,1,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-19),.south⟩
def schedule := 0x7008000000000000000001002003004000001002003004000001000000001002003000000000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 73 schedule :=
  Lift.checked (k:=72) (rs:=[6, 14, 22, 30, 38, 46, 47, 48, 49, 53, 54, 56, 61, 66, 67, 68, 69, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=72) (rs:=[6, 14, 22, 30, 38, 46, 47, 48, 49, 53, 54, 56, 61, 66, 67, 68, 69, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 73 schedule 3005 (start 21) gridSmall73x21398 := runSmall73x21398

theorem grid : Lift.gate 73 13 21 frame split 21807
    (Carrier.stop 73 schedule gridSmall73x21398) = true := by decide +kernel

theorem entered : Lift.Entry rule 21807 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 21807 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=21807) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (21807+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=21807) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 21807 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small73x21398
