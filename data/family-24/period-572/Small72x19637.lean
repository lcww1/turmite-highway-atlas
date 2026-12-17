import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x19637 72 0x700800900a000000001000000001002003004005006007008009000000000000000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 18 "" 16384 2994
#last_grid gridSmall72x19637 runSmall72x19637

namespace Small72x19637
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 47, 49, 50, 51, 52, 53, 63, 64, 66, 67]
def split : Second.Split 6 := ⟨3,4,0,0,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,19),.north⟩
def schedule := 0x700800900a000000001000000001002003004005006007008009000000000000000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 50, 51, 52, 53, 63, 64, 66, 67]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 50, 51, 52, 53, 63, 64, 66, 67]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 2994 (start 18) gridSmall72x19637 := runSmall72x19637

theorem grid : Lift.gate 72 13 18 frame split 20047
    (Carrier.stop 72 schedule gridSmall72x19637) = true := by decide +kernel

theorem entered : Lift.Entry rule 20047 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 20047 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=20047) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (20047+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=20047) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 20047 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x19637
