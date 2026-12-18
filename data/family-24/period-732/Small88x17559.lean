import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x17559 88 0x1000000001002000000000000000001000001000000000000001000000001000001002003004005000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 17 "" 16384 1943
#last_grid gridSmall88x17559 runSmall88x17559

namespace Small88x17559
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 65, 67, 68, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 84, 85, 87]
def split : Second.Split 8 := ⟨4,6,7,1,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x1000000001002000000000000000001000001000000000000001000000001000001002003004005000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 65, 67, 68, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 84, 85, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 65, 67, 68, 70, 71, 72, 73, 75, 77, 78, 79, 80, 81, 84, 85, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 1943 (start 17) gridSmall88x17559 := runSmall88x17559

theorem grid : Lift.gate 88 21 17 frame split 18072
    (Carrier.stop 88 schedule gridSmall88x17559) = true := by decide +kernel

theorem entered : Lift.Entry rule 18072 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 18072 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=18072) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (18072+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=18072) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 18072 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x17559
