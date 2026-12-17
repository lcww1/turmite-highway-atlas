import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x152076 64 0x1002000000000000001000001002003000000000001002003000001000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 41 "" 16384 35247
#last_grid gridSmall64x152076 runSmall64x152076

namespace Small64x152076
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 40, 41, 42, 44, 48, 49, 50, 54, 56, 57, 58, 59, 62, 63]
def split : Second.Split 5 := ⟨2,0,3,0,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-34,-3),.south⟩
def schedule := 0x1002000000000000001000001002003000000000001002003000001000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 44, 48, 49, 50, 54, 56, 57, 58, 59, 62, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 44, 48, 49, 50, 54, 56, 57, 58, 59, 62, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 35247 (start 41) gridSmall64x152076 := runSmall64x152076

theorem grid : Lift.gate 64 45 41 frame split 152195
    (Carrier.stop 64 schedule gridSmall64x152076) = true := by decide +kernel

theorem entered : Lift.Entry rule 152195 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 152195 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=152195) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (152195+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=152195) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 152195 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x152076
