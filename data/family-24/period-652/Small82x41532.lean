import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x41532 82 0x8009000001000000000000001002000001002000001000000000001002003004005000001002003004000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 23 "" 16384 6188
#last_grid gridSmall82x41532 runSmall82x41532

namespace Small82x41532
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 53, 58, 64, 65, 66, 68, 71, 74, 75, 76, 77, 79]
def split : Second.Split 7 := ⟨4,1,7,0,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,18),.west⟩
def schedule := 0x8009000001000000000000001002000001002000001000000000001002003004005000001002003004000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 53, 58, 64, 65, 66, 68, 71, 74, 75, 76, 77, 79]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 53, 58, 64, 65, 66, 68, 71, 74, 75, 76, 77, 79]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 6188 (start 23) gridSmall82x41532 := runSmall82x41532

theorem grid : Lift.gate 82 14 23 frame split 42040
    (Carrier.stop 82 schedule gridSmall82x41532) = true := by decide +kernel

theorem entered : Lift.Entry rule 42040 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 42040 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=42040) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (42040+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=42040) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 42040 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x41532
