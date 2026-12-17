import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x32609 82 0x800900a00b000001002000001000000000001000000001000000000001000000001002000000001002003000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 24 "" 16384 4277
#last_grid gridSmall82x32609 runSmall82x32609

namespace Small82x32609
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 52, 56, 57, 60, 61, 63, 64, 65, 67, 68, 70, 71, 72, 74, 77]
def split : Second.Split 7 := ⟨3,2,6,1,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,24),.north⟩
def schedule := 0x800900a00b000001002000001000000000001000000001000000000001000000001002000000001002003000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 56, 57, 60, 61, 63, 64, 65, 67, 68, 70, 71, 72, 74, 77]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 56, 57, 60, 61, 63, 64, 65, 67, 68, 70, 71, 72, 74, 77]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 4277 (start 24) gridSmall82x32609 := runSmall82x32609

theorem grid : Lift.gate 82 13 24 frame split 33153
    (Carrier.stop 82 schedule gridSmall82x32609) = true := by decide +kernel

theorem entered : Lift.Entry rule 33153 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 33153 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=33153) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (33153+i)) 652 (2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=33153) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 33153 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x32609
