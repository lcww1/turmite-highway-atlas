import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x11412 64 0x1000001002000001002003004000000000000001002000001000001002003000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 22 "" 16384 1563
#last_grid gridSmall64x11412 runSmall64x11412

namespace Small64x11412
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 40, 44, 46, 49, 50, 51, 52, 57, 60, 62, 63]
def split : Second.Split 5 := ⟨2,3,5,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-1),.west⟩
def schedule := 0x1000001002000001002003004000000000000001002000001000001002003000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 44, 46, 49, 50, 51, 52, 57, 60, 62, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 44, 46, 49, 50, 51, 52, 57, 60, 62, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 1563 (start 22) gridSmall64x11412 := runSmall64x11412

theorem grid : Lift.gate 64 24 22 frame split 11762
    (Carrier.stop 64 schedule gridSmall64x11412) = true := by decide +kernel

theorem entered : Lift.Entry rule 11762 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 11762 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=11762) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (11762+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=11762) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 11762 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x11412
