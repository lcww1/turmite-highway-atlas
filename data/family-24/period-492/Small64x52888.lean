import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x52888 64 0x6000001000001002003004000000000001000000001002003000000000000000001000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 27 "" 16384 9799
#last_grid gridSmall64x52888 runSmall64x52888

namespace Small64x52888
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 40, 42, 43, 44, 45, 46, 50, 51, 53, 54, 55, 60, 62]
def split : Second.Split 5 := ⟨0,2,3,2,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,36),.north⟩
def schedule := 0x6000001000001002003004000000000001000000001002003000000000000000001000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 42, 43, 44, 45, 46, 50, 51, 53, 54, 55, 60, 62]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 42, 43, 44, 45, 46, 50, 51, 53, 54, 55, 60, 62]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 9799 (start 27) gridSmall64x52888 := runSmall64x52888

theorem grid : Lift.gate 64 13 27 frame split 53285
    (Carrier.stop 64 schedule gridSmall64x52888) = true := by decide +kernel

theorem entered : Lift.Entry rule 53285 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 53285 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=53285) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (53285+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=53285) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 53285 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x52888
