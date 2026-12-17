import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x24342 64 0x600700800900a000000000001002003004005006007000001000001000000001002000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 22 "" 16384 3774
#last_grid gridSmall64x24342 runSmall64x24342

namespace Small64x24342
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 40, 43, 44, 46, 48, 56, 57, 58]
def split : Second.Split 5 := ⟨1,3,5,1,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,13),.north⟩
def schedule := 0x600700800900a000000000001002003004005006007000001000001000000001002000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 43, 44, 46, 48, 56, 57, 58]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 43, 44, 46, 48, 56, 57, 58]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 3774 (start 22) gridSmall64x24342 := runSmall64x24342

theorem grid : Lift.gate 64 14 22 frame split 24699
    (Carrier.stop 64 schedule gridSmall64x24342) = true := by decide +kernel

theorem entered : Lift.Entry rule 24699 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 24699 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=24699) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (24699+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=24699) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 24699 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x24342
