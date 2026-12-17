import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x24112 82 0x8000001002003000001002003000001002003000001000001000001002003004005006000001000001000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 23 "" 16384 3044
#last_grid gridSmall82x24112 runSmall82x24112

namespace Small82x24112
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 53, 55, 57, 64, 66, 68, 72, 76, 80]
def split : Second.Split 7 := ⟨4,4,4,0,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-10),.south⟩
def schedule := 0x8000001002003000001002003000001002003000001000001000001002003004005006000001000001000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 53, 55, 57, 64, 66, 68, 72, 76, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 53, 55, 57, 64, 66, 68, 72, 76, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 3044 (start 23) gridSmall82x24112 := runSmall82x24112

theorem grid : Lift.gate 82 15 23 frame split 24577
    (Carrier.stop 82 schedule gridSmall82x24112) = true := by decide +kernel

theorem entered : Lift.Entry rule 24577 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 24577 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=24577) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (24577+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=24577) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 24577 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x24112
