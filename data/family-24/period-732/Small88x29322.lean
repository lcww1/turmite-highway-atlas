import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x29322 88 0x1000000000000000001000000000001002003004000001002003004000001002003004005006000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 20 "" 16384 3102
#last_grid gridSmall88x29322 runSmall88x29322

namespace Small88x29322
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 60, 67, 72, 77, 78, 79, 81, 82, 83, 84, 85, 87]
def split : Second.Split 8 := ⟨2,6,6,3,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-10),.south⟩
def schedule := 0x1000000000000000001000000000001002003004000001002003004000001002003004005006000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 60, 67, 72, 77, 78, 79, 81, 82, 83, 84, 85, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 60, 67, 72, 77, 78, 79, 81, 82, 83, 84, 85, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3102 (start 20) gridSmall88x29322 := runSmall88x29322

theorem grid : Lift.gate 88 13 20 frame split 29489
    (Carrier.stop 88 schedule gridSmall88x29322) = true := by decide +kernel

theorem entered : Lift.Entry rule 29489 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 29489 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=29489) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (29489+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=29489) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 29489 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x29322
