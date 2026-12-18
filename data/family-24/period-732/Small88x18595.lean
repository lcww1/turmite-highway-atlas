import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x18595 88 0x900000000100000000000100200000000100000100000000000100000100200000100000100000000000100200300400500600700800900a00b000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 19 "" 16384 2076
#last_grid gridSmall88x18595 runSmall88x18595

namespace Small88x18595
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 60, 61, 62, 64, 66, 69, 71, 72, 73, 75, 77, 78, 81, 82, 83, 85, 86]
def split : Second.Split 8 := ⟨2,6,0,3,0,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-2),.west⟩
def schedule := 0x900000000100000000000100200000000100000100000000000100000100200000100000100000000000100200300400500600700800900a00b000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 60, 61, 62, 64, 66, 69, 71, 72, 73, 75, 77, 78, 81, 82, 83, 85, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 60, 61, 62, 64, 66, 69, 71, 72, 73, 75, 77, 78, 81, 82, 83, 85, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2076 (start 19) gridSmall88x18595 := runSmall88x18595

theorem grid : Lift.gate 88 30 19 frame split 19168
    (Carrier.stop 88 schedule gridSmall88x18595) = true := by decide +kernel

theorem entered : Lift.Entry rule 19168 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 19168 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=19168) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (19168+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=19168) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 19168 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x18595
