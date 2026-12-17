import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x16780 72 0x7008009000001000001002000000001000000001002000001000000001000001000001000001002003004005006007008000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 23 "" 16384 2273
#last_grid gridSmall72x16780 runSmall72x16780

namespace Small72x16780
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 47, 49, 51, 53, 54, 56, 59, 60, 62, 63, 66, 68]
def split : Second.Split 6 := ⟨3,1,5,0,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(3,18),.north⟩
def schedule := 0x7008009000001000001002000000001000000001002000001000000001000001000001000001002003004005006007008000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 47, 49, 51, 53, 54, 56, 59, 60, 62, 63, 66, 68]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 47, 49, 51, 53, 54, 56, 59, 60, 62, 63, 66, 68]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 2273 (start 23) gridSmall72x16780 := runSmall72x16780

theorem grid : Lift.gate 72 13 23 frame split 16929
    (Carrier.stop 72 schedule gridSmall72x16780) = true := by decide +kernel

theorem entered : Lift.Entry rule 16929 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 16929 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=16929) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (16929+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=16929) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 16929 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x16780
