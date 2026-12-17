import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x33350 64 0x6007000001002003000000001002003000001000001002003004000000000001000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 33 "" 16384 5109
#last_grid gridSmall64x33350 runSmall64x33350

namespace Small64x33350
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 40, 41, 43, 44, 45, 50, 52, 56, 57, 61]
def split : Second.Split 5 := ⟨2,3,2,0,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-26,3),.south⟩
def schedule := 0x6007000001002003000000001002003000001000001002003004000000000001000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 41, 43, 44, 45, 50, 52, 56, 57, 61]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 41, 43, 44, 45, 50, 52, 56, 57, 61]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 5109 (start 33) gridSmall64x33350 := runSmall64x33350

theorem grid : Lift.gate 64 27 33 frame split 33699
    (Carrier.stop 64 schedule gridSmall64x33350) = true := by decide +kernel

theorem entered : Lift.Entry rule 33699 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 33699 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=33699) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (33699+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=33699) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 33699 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x33350
