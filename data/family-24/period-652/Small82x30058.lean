import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x30058 82 0x8000000001000000001002000000000001002000001000001002003004000000001000000000001000001002000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 19 "" 16384 4001
#last_grid gridSmall82x30058 runSmall82x30058

namespace Small82x30058
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 54, 56, 57, 58, 60, 61, 66, 68, 71, 72, 73, 76, 77, 79, 80]
def split : Second.Split 7 := ⟨3,5,5,1,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-1),.west⟩
def schedule := 0x8000000001000000001002000000000001002000001000001002003004000000001000000000001000001002000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 54, 56, 57, 58, 60, 61, 66, 68, 71, 72, 73, 76, 77, 79, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 54, 56, 57, 58, 60, 61, 66, 68, 71, 72, 73, 76, 77, 79, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 4001 (start 19) gridSmall82x30058 := runSmall82x30058

theorem grid : Lift.gate 82 35 19 frame split 30518
    (Carrier.stop 82 schedule gridSmall82x30058) = true := by decide +kernel

theorem entered : Lift.Entry rule 30518 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 30518 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=30518) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (30518+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=30518) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 30518 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x30058
