import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x41063 72 0x7000000000000001002003004005006007008000000000001002000000001000001000000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 21 "" 16384 7259
#last_grid gridSmall72x41063 runSmall72x41063

namespace Small72x41063
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 47, 48, 50, 52, 53, 56, 57, 58, 67, 68, 69, 70]
def split : Second.Split 6 := ⟨3,4,5,0,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,-24),.east⟩
def schedule := 0x7000000000000001002003004005006007008000000000001002000000001000001000000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 48, 50, 52, 53, 56, 57, 58, 67, 68, 69, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 48, 50, 52, 53, 56, 57, 58, 67, 68, 69, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 7259 (start 21) gridSmall72x41063 := runSmall72x41063

theorem grid : Lift.gate 72 15 21 frame split 41464
    (Carrier.stop 72 schedule gridSmall72x41063) = true := by decide +kernel

theorem entered : Lift.Entry rule 41464 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 41464 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=41464) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (41464+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=41464) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 41464 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x41063
