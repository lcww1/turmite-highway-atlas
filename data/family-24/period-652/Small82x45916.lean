import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x45916 82 0x8009000001000001000001002003000001000001002000001000000000000001000001002003004005000000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 18 "" 16384 6410
#last_grid gridSmall82x45916 runSmall82x45916

namespace Small82x45916
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 52, 53, 59, 61, 62, 63, 64, 66, 69, 71, 75, 77, 79]
def split : Second.Split 7 := ⟨2,2,2,2,3,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(5,-22),.south⟩
def schedule := 0x8009000001000001000001002003000001000001002000001000000000000001000001002003004005000000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 53, 59, 61, 62, 63, 64, 66, 69, 71, 75, 77, 79]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 53, 59, 61, 62, 63, 64, 66, 69, 71, 75, 77, 79]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 6410 (start 18) gridSmall82x45916 := runSmall82x45916

theorem grid : Lift.gate 82 13 18 frame split 46409
    (Carrier.stop 82 schedule gridSmall82x45916) = true := by decide +kernel

theorem entered : Lift.Entry rule 46409 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 46409 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=46409) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (46409+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=46409) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 46409 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x45916
