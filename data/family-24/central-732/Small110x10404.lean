import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall110x10404 110 0x1000000001002003000001002003000000001000000000000001002003004000001000000000000001002003000001000000000001000001002000001002003004005000000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 12 "" 16384 1462
#last_grid gridSmall110x10404 runSmall110x10404

namespace Small110x10404
def rule := Lift.literal 109 [8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 63, 69, 72, 74, 75, 76, 78, 82, 83, 84, 85, 87, 92, 93, 94, 95, 97, 98, 102, 106, 107, 109]
def split : Second.Split 8 := ⟨3,1,4,2,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0x1000000001002003000001002003000000001000000000000001002003004000001000000000000001002003000001000000000001000001002000001002003004005000000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 110 schedule :=
  Lift.checked (k:=109) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 63, 69, 72, 74, 75, 76, 78, 82, 83, 84, 85, 87, 92, 93, 94, 95, 97, 98, 102, 106, 107, 109]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=109) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 63, 69, 72, 74, 75, 76, 78, 82, 83, 84, 85, 87, 92, 93, 94, 95, 97, 98, 102, 106, 107, 109]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 110 schedule 1462 (start 12) gridSmall110x10404 := runSmall110x10404

theorem grid : Lift.gate 110 13 12 frame split 10965
    (Carrier.stop 110 schedule gridSmall110x10404) = true := by decide +kernel

theorem entered : Lift.Entry rule 10965 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 10965 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=10965) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (10965+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=10965) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 10965 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small110x10404
