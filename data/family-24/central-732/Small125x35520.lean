import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall125x35520 125 0x1002003000000001000000000000001002000000001002000000001000000001002003000001000001002003004005006007008000001002000001002000000001002003000001002000001000001002000001002003004005000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 18 "" 16384 4800
#last_grid gridSmall125x35520 runSmall125x35520

namespace Small125x35520
def rule := Lift.literal 124 [8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 98, 102, 103, 105, 106, 109, 110, 113, 114, 115, 116, 118, 119, 123, 124]
def split : Second.Split 8 := ⟨0,3,5,5,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x1002003000000001000000000000001002000000001002000000001000000001002003000001000001002003004005006007008000001002000001002000000001002003000001002000001000001002000001002003004005000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 125 schedule :=
  Lift.checked (k:=124) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 98, 102, 103, 105, 106, 109, 110, 113, 114, 115, 116, 118, 119, 123, 124]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=124) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 98, 102, 103, 105, 106, 109, 110, 113, 114, 115, 116, 118, 119, 123, 124]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 125 schedule 4800 (start 18) gridSmall125x35520 := runSmall125x35520

theorem grid : Lift.gate 125 13 18 frame split 36157
    (Carrier.stop 125 schedule gridSmall125x35520) = true := by decide +kernel

theorem entered : Lift.Entry rule 36157 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 36157 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=36157) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (36157+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=36157) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 36157 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small125x35520
