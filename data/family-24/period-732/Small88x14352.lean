import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x14352 88 0x1000000000000001002003000001000000000001000001002000001002003004005000000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 17 "" 16384 1910
#last_grid gridSmall88x14352 runSmall88x14352

namespace Small88x14352
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 63, 69, 72, 74, 75, 76, 78, 82, 83, 84, 85, 87]
def split : Second.Split 8 := ⟨3,2,4,2,4,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0x1000000000000001002003000001000000000001000001002000001002003004005000000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 63, 69, 72, 74, 75, 76, 78, 82, 83, 84, 85, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 63, 69, 72, 74, 75, 76, 78, 82, 83, 84, 85, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 1910 (start 17) gridSmall88x14352 := runSmall88x14352

theorem grid : Lift.gate 88 13 17 frame split 14909
    (Carrier.stop 88 schedule gridSmall88x14352) = true := by decide +kernel

theorem entered : Lift.Entry rule 14909 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 14909 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=14909) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (14909+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=14909) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 14909 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x14352
