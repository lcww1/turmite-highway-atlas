import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x18554 61 0x6007008000001000001000000000000000000000001000001002003000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 24 "" 16384 2998
#last_grid gridSmall61x18554 runSmall61x18554

namespace Small61x18554
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 40, 41, 45, 47, 48, 49, 50, 51, 52, 53, 55, 57]
def split : Second.Split 5 := ⟨2,2,1,0,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(2,17),.north⟩
def schedule := 0x6007008000001000001000000000000000000000001000001002003000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 40, 41, 45, 47, 48, 49, 50, 51, 52, 53, 55, 57]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 40, 41, 45, 47, 48, 49, 50, 51, 52, 53, 55, 57]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 2998 (start 24) gridSmall61x18554 := runSmall61x18554

theorem grid : Lift.gate 61 14 24 frame split 18911
    (Carrier.stop 61 schedule gridSmall61x18554) = true := by decide +kernel

theorem entered : Lift.Entry rule 18911 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 18911 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=18911) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (18911+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=18911) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 18911 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x18554
