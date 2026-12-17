import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x47563 82 0x100000100200300400000100200000100000000000000100000100000000100000100000000100000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 29 "" 16384 6468
#last_grid gridSmall82x47563 runSmall82x47563

namespace Small82x47563
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 54, 56, 57, 59, 61, 62, 64, 66, 67, 68, 69, 71, 74, 79, 81]
def split : Second.Split 7 := ⟨4,2,1,0,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,20),.west⟩
def schedule := 0x100000100200300400000100200000100000000000000100000100000000100000100000000100000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 54, 56, 57, 59, 61, 62, 64, 66, 67, 68, 69, 71, 74, 79, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 54, 56, 57, 59, 61, 62, 64, 66, 67, 68, 69, 71, 74, 79, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 6468 (start 29) gridSmall82x47563 := runSmall82x47563

theorem grid : Lift.gate 82 15 29 frame split 48064
    (Carrier.stop 82 schedule gridSmall82x47563) = true := by decide +kernel

theorem entered : Lift.Entry rule 48064 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 48064 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=48064) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (48064+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=48064) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 48064 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x47563
