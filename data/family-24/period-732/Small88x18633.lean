import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x18633 88 0x1000000000000001002000000000001000000000001002000000001000001002003000000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 12 "" 16384 2166
#last_grid gridSmall88x18633 runSmall88x18633

namespace Small88x18633
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 66, 68, 69, 72, 73, 74, 76, 77, 78, 81, 82, 83, 84, 86, 87]
def split : Second.Split 8 := ⟨3,4,1,2,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,11),.north⟩
def schedule := 0x1000000000000001002000000000001000000000001002000000001000001002003000000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 66, 68, 69, 72, 73, 74, 76, 77, 78, 81, 82, 83, 84, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 66, 68, 69, 72, 73, 74, 76, 77, 78, 81, 82, 83, 84, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2166 (start 12) gridSmall88x18633 := runSmall88x18633

theorem grid : Lift.gate 88 13 12 frame split 19171
    (Carrier.stop 88 schedule gridSmall88x18633) = true := by decide +kernel

theorem entered : Lift.Entry rule 19171 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 19171 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=19171) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (19171+i)) 732 (2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=19171) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 19171 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x18633
