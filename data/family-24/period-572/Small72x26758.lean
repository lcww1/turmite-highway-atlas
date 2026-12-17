import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x26758 72 0x7000000000000000000001000001002003000001002003004000001000001002000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 19 "" 16384 3921
#last_grid gridSmall72x26758 runSmall72x26758

namespace Small72x26758
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 47, 49, 52, 54, 59, 63, 65, 66, 67, 68, 69, 70]
def split : Second.Split 6 := ⟨1,3,2,2,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0x7000000000000000000001000001002003000001002003004000001000001002000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 52, 54, 59, 63, 65, 66, 67, 68, 69, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 52, 54, 59, 63, 65, 66, 67, 68, 69, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 3921 (start 19) gridSmall72x26758 := runSmall72x26758

theorem grid : Lift.gate 72 13 19 frame split 27183
    (Carrier.stop 72 schedule gridSmall72x26758) = true := by decide +kernel

theorem entered : Lift.Entry rule 27183 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 27183 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=27183) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (27183+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=27183) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 27183 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x26758
