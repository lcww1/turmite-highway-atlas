import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x33232 64 0x6007000000000001002003004000001000000000000000001000001000000000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 19 "" 16384 6616
#last_grid gridSmall64x33232 runSmall64x33232

namespace Small64x33232
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 54, 59, 60, 61]
def split : Second.Split 5 := ⟨1,2,1,1,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,28),.west⟩
def schedule := 0x6007000000000001002003004000001000000000000000001000001000000000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 54, 59, 60, 61]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 41, 42, 43, 44, 46, 48, 49, 50, 51, 52, 54, 59, 60, 61]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 6616 (start 19) gridSmall64x33232 := runSmall64x33232

theorem grid : Lift.gate 64 15 19 frame split 33608
    (Carrier.stop 64 schedule gridSmall64x33232) = true := by decide +kernel

theorem entered : Lift.Entry rule 33608 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 33608 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=33608) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (33608+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=33608) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 33608 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x33232
