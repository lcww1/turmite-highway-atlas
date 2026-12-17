import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall62x13661 62 0x1000000000001000000000001000001000001002000000000000001002000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 14 "" 16384 2039
#last_grid gridSmall62x13661 runSmall62x13661

namespace Small62x13661
def rule := Lift.literal 61 [5, 12, 19, 26, 33, 40, 43, 44, 45, 46, 49, 51, 53, 54, 55, 57, 58, 59, 61]
def split : Second.Split 5 := ⟨0,1,1,2,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-12),.east⟩
def schedule := 0x1000000000001000000000001000001000001002000000000000001002000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 62 schedule :=
  Lift.checked (k:=61) (rs:=[5, 12, 19, 26, 33, 40, 43, 44, 45, 46, 49, 51, 53, 54, 55, 57, 58, 59, 61]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=61) (rs:=[5, 12, 19, 26, 33, 40, 43, 44, 45, 46, 49, 51, 53, 54, 55, 57, 58, 59, 61]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 62 schedule 2039 (start 14) gridSmall62x13661 := runSmall62x13661

theorem grid : Lift.gate 62 15 14 frame split 14288
    (Carrier.stop 62 schedule gridSmall62x13661) = true := by decide +kernel

theorem entered : Lift.Entry rule 14288 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 14288 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=14288) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (14288+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=14288) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 14288 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small62x13661
