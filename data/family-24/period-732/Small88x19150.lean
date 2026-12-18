import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x19150 88 0x9000000001000001000000001002003004000000000001002003004000000000001002003004000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 13 "" 16384 2361
#last_grid gridSmall88x19150 runSmall88x19150

namespace Small88x19150
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 66, 67, 68, 73, 74, 75, 80, 81, 83, 85, 86]
def split : Second.Split 8 := ⟨0,4,8,5,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0x9000000001000001000000001002003004000000000001002003004000000000001002003004000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 66, 67, 68, 73, 74, 75, 80, 81, 83, 85, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 66, 67, 68, 73, 74, 75, 80, 81, 83, 85, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2361 (start 13) gridSmall88x19150 := runSmall88x19150

theorem grid : Lift.gate 88 13 13 frame split 19787
    (Carrier.stop 88 schedule gridSmall88x19150) = true := by decide +kernel

theorem entered : Lift.Entry rule 19787 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 19787 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=19787) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (19787+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=19787) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 19787 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x19150
