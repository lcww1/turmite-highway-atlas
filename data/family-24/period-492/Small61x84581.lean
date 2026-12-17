import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x84581 61 0x6007000001000001002000000001000001000001000000000000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 29 "" 16384 17792
#last_grid gridSmall61x84581 runSmall61x84581

namespace Small61x84581
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 39, 42, 43, 44, 45, 46, 48, 50, 52, 53, 56, 58]
def split : Second.Split 5 := ⟨0,2,1,2,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-27),.east⟩
def schedule := 0x6007000001000001002000000001000001000001000000000000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 44, 45, 46, 48, 50, 52, 53, 56, 58]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 44, 45, 46, 48, 50, 52, 53, 56, 58]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 17792 (start 29) gridSmall61x84581 := runSmall61x84581

theorem grid : Lift.gate 61 15 29 frame split 85002
    (Carrier.stop 61 schedule gridSmall61x84581) = true := by decide +kernel

theorem entered : Lift.Entry rule 85002 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 85002 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=85002) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (85002+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=85002) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 85002 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x84581
