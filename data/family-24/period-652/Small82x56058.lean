import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x56058 82 0x8009000000001002003004005006007000000001002003000001000001000000001000000000000001000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 22 "" 16384 8898
#last_grid gridSmall82x56058 runSmall82x56058

namespace Small82x56058
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 53, 55, 56, 57, 58, 60, 61, 63, 65, 69, 70, 78, 79]
def split : Second.Split 7 := ⟨4,5,3,0,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-14),.south⟩
def schedule := 0x8009000000001002003004005006007000000001002003000001000001000000001000000000000001000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 53, 55, 56, 57, 58, 60, 61, 63, 65, 69, 70, 78, 79]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 53, 55, 56, 57, 58, 60, 61, 63, 65, 69, 70, 78, 79]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 8898 (start 22) gridSmall82x56058 := runSmall82x56058

theorem grid : Lift.gate 82 13 22 frame split 56265
    (Carrier.stop 82 schedule gridSmall82x56058) = true := by decide +kernel

theorem entered : Lift.Entry rule 56265 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 56265 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=56265) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (56265+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=56265) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 56265 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x56058
