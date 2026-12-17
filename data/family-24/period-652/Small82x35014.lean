import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x35014 82 0x100000100200300400000000000100000000100200000100000000100200300000000000000100200300400500600700800900a00b000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 26 "" 16384 4413
#last_grid gridSmall82x35014 runSmall82x35014

namespace Small82x35014
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 55, 56, 57, 58, 62, 63, 65, 68, 69, 71, 72, 73, 78, 80, 81]
def split : Second.Split 7 := ⟨3,0,6,1,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-7),.south⟩
def schedule := 0x100000100200300400000000000100000000100200000100000000100200300000000000000100200300400500600700800900a00b000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 55, 56, 57, 58, 62, 63, 65, 68, 69, 71, 72, 73, 78, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 55, 56, 57, 58, 62, 63, 65, 68, 69, 71, 72, 73, 78, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 4413 (start 26) gridSmall82x35014 := runSmall82x35014

theorem grid : Lift.gate 82 15 26 frame split 35199
    (Carrier.stop 82 schedule gridSmall82x35014) = true := by decide +kernel

theorem entered : Lift.Entry rule 35199 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 35199 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=35199) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (35199+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=35199) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 35199 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x35014
