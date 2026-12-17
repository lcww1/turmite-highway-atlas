import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x88347 64 0x1000000000001002003004005000000000001002003000000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 40 "" 16384 18197
#last_grid gridSmall64x88347 runSmall64x88347

namespace Small64x88347
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 40, 41, 42, 46, 47, 48, 54, 55, 56, 58, 59, 60, 61, 62, 63]
def split : Second.Split 5 := ⟨1,2,2,1,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-31,39),.west⟩
def schedule := 0x1000000000001002003004005000000000001002003000000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 41, 42, 46, 47, 48, 54, 55, 56, 58, 59, 60, 61, 62, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 41, 42, 46, 47, 48, 54, 55, 56, 58, 59, 60, 61, 62, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 18197 (start 40) gridSmall64x88347 := runSmall64x88347

theorem grid : Lift.gate 64 15 40 frame split 88710
    (Carrier.stop 64 schedule gridSmall64x88347) = true := by decide +kernel

theorem entered : Lift.Entry rule 88710 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 88710 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=88710) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (88710+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=88710) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 88710 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x88347
