import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x51039 61 0x6000001002000000001000001002000001002000000001002003000001002003004005006007008000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 41 "" 16384 7488
#last_grid gridSmall61x51039 runSmall61x51039

namespace Small61x51039
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 42, 46, 47, 50, 53, 55, 56, 59]
def split : Second.Split 5 := ⟨2,1,0,0,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-17),.east⟩
def schedule := 0x6000001002000000001000001002000001002000000001002003000001002003004005006007008000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 42, 46, 47, 50, 53, 55, 56, 59]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 42, 46, 47, 50, 53, 55, 56, 59]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 7488 (start 41) gridSmall61x51039 := runSmall61x51039

theorem grid : Lift.gate 61 18 41 frame split 51230
    (Carrier.stop 61 schedule gridSmall61x51039) = true := by decide +kernel

theorem entered : Lift.Entry rule 51230 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 51230 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=51230) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (51230+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=51230) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 51230 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x51039
