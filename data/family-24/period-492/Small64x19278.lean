import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x19278 64 0x6007000001002003004000001000001002000001000000001000000000000001000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 31 "" 16384 3223
#last_grid gridSmall64x19278 runSmall64x19278

namespace Small64x19278
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 40, 41, 43, 44, 45, 46, 48, 49, 51, 54, 56, 61]
def split : Second.Split 5 := ⟨0,3,1,2,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,-1),.south⟩
def schedule := 0x6007000001002003004000001000001002000001000000001000000000000001000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 43, 44, 45, 46, 48, 49, 51, 54, 56, 61]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 43, 44, 45, 46, 48, 49, 51, 54, 56, 61]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 3223 (start 31) gridSmall64x19278 := runSmall64x19278

theorem grid : Lift.gate 64 27 31 frame split 19643
    (Carrier.stop 64 schedule gridSmall64x19278) = true := by decide +kernel

theorem entered : Lift.Entry rule 19643 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 19643 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=19643) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (19643+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=19643) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 19643 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x19278
