import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall62x32932 62 0x6000000000000000000000000001002000000001002000000001002003004000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 26 "" 16384 6036
#last_grid gridSmall62x32932 runSmall62x32932

namespace Small62x32932
def rule := Lift.literal 61 [5, 12, 19, 26, 33, 39, 40, 45, 46, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60]
def split : Second.Split 5 := ⟨1,0,3,1,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,-2),.south⟩
def schedule := 0x6000000000000000000000000001002000000001002000000001002003004000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 62 schedule :=
  Lift.checked (k:=61) (rs:=[5, 12, 19, 26, 33, 39, 40, 45, 46, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=61) (rs:=[5, 12, 19, 26, 33, 39, 40, 45, 46, 49, 50, 53, 54, 55, 56, 57, 58, 59, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 62 schedule 6036 (start 26) gridSmall62x32932 := runSmall62x32932

theorem grid : Lift.gate 62 26 26 frame split 33313
    (Carrier.stop 62 schedule gridSmall62x32932) = true := by decide +kernel

theorem entered : Lift.Entry rule 33313 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 33313 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=33313) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (33313+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=33313) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 33313 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small62x32932
