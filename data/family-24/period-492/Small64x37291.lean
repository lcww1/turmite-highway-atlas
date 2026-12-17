import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x37291 64 0x1002000001002000001000001000001000000001000000000001002000000001002003004005006007008000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 32 "" 16384 5945
#last_grid gridSmall64x37291 runSmall64x37291

namespace Small64x37291
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 42, 43, 46, 47, 48, 50, 51, 53, 55, 57, 60, 63]
def split : Second.Split 5 := ⟨0,3,0,2,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,4),.east⟩
def schedule := 0x1002000001002000001000001000001000000001000000000001002000000001002003004005006007008000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 42, 43, 46, 47, 48, 50, 51, 53, 55, 57, 60, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 42, 43, 46, 47, 48, 50, 51, 53, 55, 57, 60, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 5945 (start 32) gridSmall64x37291 := runSmall64x37291

theorem grid : Lift.gate 64 31 32 frame split 37676
    (Carrier.stop 64 schedule gridSmall64x37291) = true := by decide +kernel

theorem entered : Lift.Entry rule 37676 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 37676 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=37676) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (37676+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=37676) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 37676 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x37291
