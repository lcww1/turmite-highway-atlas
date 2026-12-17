import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x16169 82 0x800900a00b000000000001002003000000000001002003004000001000000000000001002000001000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 17 "" 16384 2404
#last_grid gridSmall82x16169 runSmall82x16169

namespace Small82x16169
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 54, 56, 59, 60, 61, 62, 64, 69, 70, 71, 75, 76, 77]
def split : Second.Split 7 := ⟨3,1,7,1,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,8),.west⟩
def schedule := 0x800900a00b000000000001002003000000000001002003004000001000000000000001002000001000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 56, 59, 60, 61, 62, 64, 69, 70, 71, 75, 76, 77]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 56, 59, 60, 61, 62, 64, 69, 70, 71, 75, 76, 77]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 2404 (start 17) gridSmall82x16169 := runSmall82x16169

theorem grid : Lift.gate 82 14 17 frame split 16308
    (Carrier.stop 82 schedule gridSmall82x16169) = true := by decide +kernel

theorem entered : Lift.Entry rule 16308 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 16308 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=16308) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (16308+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=16308) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 16308 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x16169
