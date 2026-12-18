import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x46902 88 0x1002003004000001002000000000000001000001002000001000000001000000000000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 21 "" 16384 7882
#last_grid gridSmall88x46902 runSmall88x46902

namespace Small88x46902
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 58, 59, 60, 61, 63, 64, 66, 69, 71, 72, 73, 74, 77, 82, 83, 84, 85, 86, 87]
def split : Second.Split 8 := ⟨1,4,3,4,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,17),.north⟩
def schedule := 0x1002003004000001002000000000000001000001002000001000000001000000000000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 59, 60, 61, 63, 64, 66, 69, 71, 72, 73, 74, 77, 82, 83, 84, 85, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 59, 60, 61, 63, 64, 66, 69, 71, 72, 73, 74, 77, 82, 83, 84, 85, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 7882 (start 21) gridSmall88x46902 := runSmall88x46902

theorem grid : Lift.gate 88 16 21 frame split 47499
    (Carrier.stop 88 schedule gridSmall88x46902) = true := by decide +kernel

theorem entered : Lift.Entry rule 47499 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 47499 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=47499) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (47499+i)) 732 (2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=47499) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 47499 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x46902
