import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x61994 64 0x1002000001002000000000000000000001002003004005006007008009000000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 34 "" 16384 11079
#last_grid gridSmall64x61994 runSmall64x61994

namespace Small64x61994
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 40, 41, 42, 52, 53, 54, 55, 56, 57, 60, 63]
def split : Second.Split 5 := ⟨2,3,0,0,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-27,27),.west⟩
def schedule := 0x1002000001002000000000000000000001002003004005006007008009000000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 41, 42, 52, 53, 54, 55, 56, 57, 60, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 41, 42, 52, 53, 54, 55, 56, 57, 60, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 11079 (start 34) gridSmall64x61994 := runSmall64x61994

theorem grid : Lift.gate 64 16 34 frame split 62350
    (Carrier.stop 64 schedule gridSmall64x61994) = true := by decide +kernel

theorem entered : Lift.Entry rule 62350 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 62350 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=62350) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (62350+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=62350) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 62350 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x61994
