import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x39162 88 0x1000000000001000000000001000001002003000001000000001002000000001000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 14 "" 16384 6401
#last_grid gridSmall88x39162 runSmall88x39162

namespace Small88x39162
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 67, 68, 70, 74, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87]
def split : Second.Split 8 := ⟨2,3,4,3,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1000000000001000000000001000001002003000001000000001002000000001000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 67, 68, 70, 74, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 67, 68, 70, 74, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 6401 (start 14) gridSmall88x39162 := runSmall88x39162

theorem grid : Lift.gate 88 13 14 frame split 39715
    (Carrier.stop 88 schedule gridSmall88x39162) = true := by decide +kernel

theorem entered : Lift.Entry rule 39715 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 39715 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=39715) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (39715+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=39715) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 39715 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x39162
