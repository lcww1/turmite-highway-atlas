import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x35935 64 0x1000001002000001000001000001000001000001002003000000000000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 26 "" 16384 7710
#last_grid gridSmall64x35935 runSmall64x35935

namespace Small64x35935
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 44, 45, 49, 51, 53, 55, 57, 60, 62, 63]
def split : Second.Split 5 := ⟨0,2,2,2,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,20),.west⟩
def schedule := 0x1000001002000001000001000001000001000001002003000000000000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 44, 45, 49, 51, 53, 55, 57, 60, 62, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 44, 45, 49, 51, 53, 55, 57, 60, 62, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 7710 (start 26) gridSmall64x35935 := runSmall64x35935

theorem grid : Lift.gate 64 20 26 frame split 36356
    (Carrier.stop 64 schedule gridSmall64x35935) = true := by decide +kernel

theorem entered : Lift.Entry rule 36356 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 36356 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=36356) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (36356+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=36356) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 36356 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x35935
