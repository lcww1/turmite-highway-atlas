import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x32651 64 0x1002000000001002003000001002000001002003000000000000001002003000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 21 "" 16384 5763
#last_grid gridSmall64x32651 runSmall64x32651

namespace Small64x32651
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 40, 41, 45, 46, 47, 48, 52, 55, 59, 60, 63]
def split : Second.Split 5 := ⟨0,3,5,2,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,-28),.east⟩
def schedule := 0x1002000000001002003000001002000001002003000000000000001002003000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 41, 45, 46, 47, 48, 52, 55, 59, 60, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 41, 45, 46, 47, 48, 52, 55, 59, 60, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 5763 (start 21) gridSmall64x32651 := runSmall64x32651

theorem grid : Lift.gate 64 14 21 frame split 33024
    (Carrier.stop 64 schedule gridSmall64x32651) = true := by decide +kernel

theorem entered : Lift.Entry rule 33024 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 33024 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=33024) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (33024+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=33024) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 33024 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x32651
