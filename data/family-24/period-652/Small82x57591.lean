import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x57591 82 0x8000000000000001002003000000000001000001002000001000001000000000001000001000001000000001002003004005006007008009000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 34 "" 16384 8447
#last_grid gridSmall82x57591 runSmall82x57591

namespace Small82x57591
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 53, 54, 56, 58, 60, 61, 62, 64, 66, 69, 71, 72, 73, 77, 78, 79, 80]
def split : Second.Split 7 := ⟨0,2,6,4,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,14),.east⟩
def schedule := 0x8000000000000001002003000000000001000001002000001000001000000000001000001000001000000001002003004005006007008009000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 53, 54, 56, 58, 60, 61, 62, 64, 66, 69, 71, 72, 73, 77, 78, 79, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 53, 54, 56, 58, 60, 61, 62, 64, 66, 69, 71, 72, 73, 77, 78, 79, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 8447 (start 34) gridSmall82x57591 := runSmall82x57591

theorem grid : Lift.gate 82 48 34 frame split 58124
    (Carrier.stop 82 schedule gridSmall82x57591) = true := by decide +kernel

theorem entered : Lift.Entry rule 58124 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 58124 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=58124) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (58124+i)) 652 (2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=58124) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 58124 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x57591
