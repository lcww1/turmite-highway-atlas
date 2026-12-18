import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x51116 88 0x1000001000000001000000000000000001002003000001000000001000001000001002000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 19 "" 16384 7657
#last_grid gridSmall88x51116 runSmall88x51116

namespace Small88x51116
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 60, 63, 65, 67, 68, 70, 74, 75, 76, 77, 78, 80, 81, 83, 85, 86, 87]
def split : Second.Split 8 := ⟨3,1,2,2,5,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,8),.north⟩
def schedule := 0x1000001000000001000000000000000001002003000001000000001000001000001002000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 63, 65, 67, 68, 70, 74, 75, 76, 77, 78, 80, 81, 83, 85, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 63, 65, 67, 68, 70, 74, 75, 76, 77, 78, 80, 81, 83, 85, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 7657 (start 19) gridSmall88x51116 := runSmall88x51116

theorem grid : Lift.gate 88 21 19 frame split 51677
    (Carrier.stop 88 schedule gridSmall88x51116) = true := by decide +kernel

theorem entered : Lift.Entry rule 51677 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 51677 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=51677) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (51677+i)) 732 (2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=51677) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 51677 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x51116
