import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x412013 61 0x6000000001002003000001002003004000000000000001002003004005006000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 70 "" 16384 74412
#last_grid gridSmall61x412013 runSmall61x412013

namespace Small61x412013
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 39, 46, 47, 48, 49, 54, 58, 59]
def split : Second.Split 5 := ⟨0,0,1,2,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(52,5),.north⟩
def schedule := 0x6000000001002003000001002003004000000000000001002003004005006000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 46, 47, 48, 49, 54, 58, 59]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 46, 47, 48, 49, 54, 58, 59]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 74412 (start 70) gridSmall61x412013 := runSmall61x412013

theorem grid : Lift.gate 61 46 70 frame split 412411
    (Carrier.stop 61 schedule gridSmall61x412013) = true := by decide +kernel

theorem entered : Lift.Entry rule 412411 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 412411 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=412411) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (412411+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=412411) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 412411 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x412013
