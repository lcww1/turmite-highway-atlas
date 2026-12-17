import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x45454 72 0x7000000000001000000001002003004000001000000001000000001000001002003004005006000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 24 "" 16384 6025
#last_grid gridSmall72x45454 runSmall72x45454

namespace Small72x45454
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 52, 54, 55, 57, 58, 60, 65, 66, 68, 69, 70]
def split : Second.Split 6 := ⟨0,0,1,3,4,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,16),.north⟩
def schedule := 0x7000000000001000000001002003004000001000000001000000001000001002003004005006000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 52, 54, 55, 57, 58, 60, 65, 66, 68, 69, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 52, 54, 55, 57, 58, 60, 65, 66, 68, 69, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 6025 (start 24) gridSmall72x45454 := runSmall72x45454

theorem grid : Lift.gate 72 15 24 frame split 45989
    (Carrier.stop 72 schedule gridSmall72x45454) = true := by decide +kernel

theorem entered : Lift.Entry rule 45989 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 45989 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=45989) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (45989+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=45989) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 45989 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x45454
