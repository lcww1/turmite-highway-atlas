import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x30298 64 0x6007000001000001002000000001002003004000000000000000001000001002003000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 19 "" 16384 5655
#last_grid gridSmall64x30298 runSmall64x30298

namespace Small64x30298
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 40, 44, 46, 47, 48, 49, 50, 55, 56, 59, 61]
def split : Second.Split 5 := ⟨2,1,4,0,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,10),.north⟩
def schedule := 0x6007000001000001002000000001002003004000000000000000001000001002003000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 44, 46, 47, 48, 49, 50, 55, 56, 59, 61]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 44, 46, 47, 48, 49, 50, 55, 56, 59, 61]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 5655 (start 19) gridSmall64x30298 := runSmall64x30298

theorem grid : Lift.gate 64 20 19 frame split 30753
    (Carrier.stop 64 schedule gridSmall64x30298) = true := by decide +kernel

theorem entered : Lift.Entry rule 30753 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 30753 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=30753) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (30753+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=30753) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 30753 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x30298
