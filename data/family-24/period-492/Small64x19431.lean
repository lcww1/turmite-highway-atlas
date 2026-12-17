import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x19431 64 0x1002003004000001000000001002000001002003004005000000001002003004005006007008000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 17 "" 16384 2689
#last_grid gridSmall64x19431 runSmall64x19431

namespace Small64x19431
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 42, 43, 49, 52, 53, 55, 60, 61, 62, 63]
def split : Second.Split 5 := ⟨0,3,1,2,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,4),.east⟩
def schedule := 0x1002003004000001000000001002000001002003004005000000001002003004005006007008000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 42, 43, 49, 52, 53, 55, 60, 61, 62, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 42, 43, 49, 52, 53, 55, 60, 61, 62, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 2689 (start 17) gridSmall64x19431 := runSmall64x19431

theorem grid : Lift.gate 64 32 17 frame split 19816
    (Carrier.stop 64 schedule gridSmall64x19431) = true := by decide +kernel

theorem entered : Lift.Entry rule 19816 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 19816 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=19816) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (19816+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=19816) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 19816 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x19431
