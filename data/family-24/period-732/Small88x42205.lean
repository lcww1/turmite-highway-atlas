import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x42205 88 0x1000000001002003004005000001000001000000001000000001002003004000000000001000001002000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 24 "" 16384 5400
#last_grid gridSmall88x42205 runSmall88x42205

namespace Small88x42205
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 61, 63, 64, 65, 70, 71, 73, 74, 76, 78, 84, 85, 87]
def split : Second.Split 8 := ⟨0,1,6,5,5,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,7),.north⟩
def schedule := 0x1000000001002003004005000001000001000000001000000001002003004000000000001000001002000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 61, 63, 64, 65, 70, 71, 73, 74, 76, 78, 84, 85, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 61, 63, 64, 65, 70, 71, 73, 74, 76, 78, 84, 85, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 5400 (start 24) gridSmall88x42205 := runSmall88x42205

theorem grid : Lift.gate 88 20 24 frame split 42471
    (Carrier.stop 88 schedule gridSmall88x42205) = true := by decide +kernel

theorem entered : Lift.Entry rule 42471 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 42471 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=42471) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (42471+i)) 732 (2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=42471) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 42471 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x42205
