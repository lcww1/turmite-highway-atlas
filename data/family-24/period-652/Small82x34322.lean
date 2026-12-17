import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x34322 82 0x1002003004000001002000001002003000001000001000001002003004005000000001000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 17 "" 16384 5249
#last_grid gridSmall82x34322 runSmall82x34322

namespace Small82x34322
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 55, 57, 58, 64, 66, 68, 72, 75, 80, 81]
def split : Second.Split 7 := ⟨2,3,2,2,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0x1002003004000001002000001002003000001000001000001002003004005000000001000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 57, 58, 64, 66, 68, 72, 75, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 57, 58, 64, 66, 68, 72, 75, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 5249 (start 17) gridSmall82x34322 := runSmall82x34322

theorem grid : Lift.gate 82 21 17 frame split 34827
    (Carrier.stop 82 schedule gridSmall82x34322) = true := by decide +kernel

theorem entered : Lift.Entry rule 34827 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 34827 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=34827) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (34827+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=34827) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 34827 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x34322
