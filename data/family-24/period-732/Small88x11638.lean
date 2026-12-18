import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x11638 88 0x1000000000001002003004005006007000000000000000000000000001002003004000000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1397
#last_grid gridSmall88x11638 runSmall88x11638

namespace Small88x11638
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 67, 68, 69, 70, 71, 72, 73, 74, 82, 83, 84, 86, 87]
def split : Second.Split 8 := ⟨2,2,8,3,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1000000000001002003004005006007000000000000000000000000001002003004000000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 67, 68, 69, 70, 71, 72, 73, 74, 82, 83, 84, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 67, 68, 69, 70, 71, 72, 73, 74, 82, 83, 84, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 1397 (start 11) gridSmall88x11638 := runSmall88x11638

theorem grid : Lift.gate 88 13 11 frame split 12199
    (Carrier.stop 88 schedule gridSmall88x11638) = true := by decide +kernel

theorem entered : Lift.Entry rule 12199 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 12199 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=12199) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (12199+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=12199) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 12199 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x11638
