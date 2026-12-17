import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x20292 82 0x8000000000001002000001002003004000000000001000001002000000000001000001002003000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 17 "" 16384 2545
#last_grid gridSmall82x20292 runSmall82x20292

namespace Small82x20292
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 55, 59, 61, 62, 63, 66, 68, 69, 70, 75, 78, 79, 80]
def split : Second.Split 7 := ⟨2,5,2,2,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-16),.east⟩
def schedule := 0x8000000000001002000001002003004000000000001000001002000000000001000001002003000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 59, 61, 62, 63, 66, 68, 69, 70, 75, 78, 79, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 59, 61, 62, 63, 66, 68, 69, 70, 75, 78, 79, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 2545 (start 17) gridSmall82x20292 := runSmall82x20292

theorem grid : Lift.gate 82 18 17 frame split 20760
    (Carrier.stop 82 schedule gridSmall82x20292) = true := by decide +kernel

theorem entered : Lift.Entry rule 20760 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 20760 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=20760) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (20760+i)) 652 (2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=20760) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 20760 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x20292
