import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x27965 64 0x6007000000000001000000001000001002003004005006000001000001000000000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 32 "" 16384 4199
#last_grid gridSmall64x27965 runSmall64x27965

namespace Small64x27965
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 40, 41, 42, 43, 45, 47, 54, 56, 57, 59, 60, 61]
def split : Second.Split 5 := ⟨0,1,5,2,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-27,-13),.west⟩
def schedule := 0x6007000000000001000000001000001002003004005006000001000001000000000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 41, 42, 43, 45, 47, 54, 56, 57, 59, 60, 61]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 41, 42, 43, 45, 47, 54, 56, 57, 59, 60, 61]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 4199 (start 32) gridSmall64x27965 := runSmall64x27965

theorem grid : Lift.gate 64 43 32 frame split 28386
    (Carrier.stop 64 schedule gridSmall64x27965) = true := by decide +kernel

theorem entered : Lift.Entry rule 28386 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 28386 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=28386) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (28386+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=28386) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 28386 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x27965
