import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x11900 88 0x1002003004005006000001002000001000001002000001002003004005000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1374
#last_grid gridSmall88x11900 runSmall88x11900

namespace Small88x11900
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 83, 84, 85, 86, 87]
def split : Second.Split 8 := ⟨3,2,5,2,4,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x1002003004005006000001002000001000001002000001002003004005000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 83, 84, 85, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 83, 84, 85, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 1374 (start 11) gridSmall88x11900 := runSmall88x11900

theorem grid : Lift.gate 88 13 11 frame split 12457
    (Carrier.stop 88 schedule gridSmall88x11900) = true := by decide +kernel

theorem entered : Lift.Entry rule 12457 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 12457 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=12457) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (12457+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=12457) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 12457 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x11900
