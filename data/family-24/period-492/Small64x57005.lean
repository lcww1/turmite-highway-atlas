import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x57005 64 0x6007000001000001002003000000001000001000000001000001000000001000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 21 "" 16384 9888
#last_grid gridSmall64x57005 runSmall64x57005

namespace Small64x57005
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 42, 44, 45, 47, 49, 50, 52, 54, 55, 59, 61]
def split : Second.Split 5 := ⟨0,0,5,2,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(49,3),.east⟩
def schedule := 0x6007000001000001002003000000001000001000000001000001000000001000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 42, 44, 45, 47, 49, 50, 52, 54, 55, 59, 61]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 42, 44, 45, 47, 49, 50, 52, 54, 55, 59, 61]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 9888 (start 21) gridSmall64x57005 := runSmall64x57005

theorem grid : Lift.gate 64 31 21 frame split 57426
    (Carrier.stop 64 schedule gridSmall64x57005) = true := by decide +kernel

theorem entered : Lift.Entry rule 57426 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 57426 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=57426) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (57426+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=57426) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 57426 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x57005
