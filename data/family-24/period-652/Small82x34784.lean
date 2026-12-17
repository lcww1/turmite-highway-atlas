import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x34784 82 0x1002000001002003004000001000000000001002003000000000001002000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 21 "" 16384 4553
#last_grid gridSmall82x34784 runSmall82x34784

namespace Small82x34784
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 55, 58, 59, 60, 64, 65, 66, 68, 73, 76, 77, 78, 79, 80, 81]
def split : Second.Split 7 := ⟨4,1,6,0,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-7),.south⟩
def schedule := 0x1002000001002003004000001000000000001002003000000000001002000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 58, 59, 60, 64, 65, 66, 68, 73, 76, 77, 78, 79, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 58, 59, 60, 64, 65, 66, 68, 73, 76, 77, 78, 79, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 4553 (start 21) gridSmall82x34784 := runSmall82x34784

theorem grid : Lift.gate 82 29 21 frame split 34927
    (Carrier.stop 82 schedule gridSmall82x34784) = true := by decide +kernel

theorem entered : Lift.Entry rule 34927 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 34927 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=34927) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (34927+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=34927) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 34927 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x34784
