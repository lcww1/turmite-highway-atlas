import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x35354 82 0x1002000000001002003000001000001000000000001002003000001002003004000001002000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 21 "" 16384 4837
#last_grid gridSmall82x35354 runSmall82x35354

namespace Small82x35354
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 52, 55, 60, 64, 65, 66, 68, 70, 74, 75, 78, 79, 80, 81]
def split : Second.Split 7 := ⟨3,0,3,1,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,23),.west⟩
def schedule := 0x1002000000001002003000001000001000000000001002003000001002003004000001002000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 55, 60, 64, 65, 66, 68, 70, 74, 75, 78, 79, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 55, 60, 64, 65, 66, 68, 70, 74, 75, 78, 79, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 4837 (start 21) gridSmall82x35354 := runSmall82x35354

theorem grid : Lift.gate 82 15 21 frame split 35906
    (Carrier.stop 82 schedule gridSmall82x35354) = true := by decide +kernel

theorem entered : Lift.Entry rule 35906 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 35906 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=35906) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (35906+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=35906) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 35906 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x35354
