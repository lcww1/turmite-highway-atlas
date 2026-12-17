import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x31737 64 0x1002003000001002003000001000001000001000000000001002003004000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 26 "" 16384 5461
#last_grid gridSmall64x31737 runSmall64x31737

namespace Small64x31737
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 40, 41, 46, 47, 48, 50, 52, 54, 58, 62, 63]
def split : Second.Split 5 := ⟨1,3,1,1,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,15),.west⟩
def schedule := 0x1002003000001002003000001000001000001000000000001002003004000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 46, 47, 48, 50, 52, 54, 58, 62, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 46, 47, 48, 50, 52, 54, 58, 62, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 5461 (start 26) gridSmall64x31737 := runSmall64x31737

theorem grid : Lift.gate 64 19 26 frame split 32094
    (Carrier.stop 64 schedule gridSmall64x31737) = true := by decide +kernel

theorem entered : Lift.Entry rule 32094 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 32094 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=32094) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (32094+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=32094) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 32094 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x31737
