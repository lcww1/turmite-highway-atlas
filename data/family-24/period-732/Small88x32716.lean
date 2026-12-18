import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x32716 88 0x9000000001000000000001002003004000000001000001002003004000001002000000000000001000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 18 "" 16384 4440
#last_grid gridSmall88x32716 runSmall88x32716

namespace Small88x32716
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 60, 62, 63, 64, 65, 68, 73, 75, 76, 81, 82, 83, 85, 86]
def split : Second.Split 8 := ⟨0,2,6,5,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0x9000000001000000000001002003004000000001000001002003004000001002000000000000001000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 60, 62, 63, 64, 65, 68, 73, 75, 76, 81, 82, 83, 85, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 60, 62, 63, 64, 65, 68, 73, 75, 76, 81, 82, 83, 85, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 4440 (start 18) gridSmall88x32716 := runSmall88x32716

theorem grid : Lift.gate 88 16 18 frame split 33353
    (Carrier.stop 88 schedule gridSmall88x32716) = true := by decide +kernel

theorem entered : Lift.Entry rule 33353 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 33353 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=33353) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (33353+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=33353) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 33353 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x32716
