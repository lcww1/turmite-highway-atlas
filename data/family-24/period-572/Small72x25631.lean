import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x25631 72 0x1002000001000001002000000000001000000000000000000000000001002000000001002000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 23 "" 16384 3882
#last_grid gridSmall72x25631 runSmall72x25631

namespace Small72x25631
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 66, 68, 71]
def split : Second.Split 6 := ⟨0,1,0,3,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,30),.west⟩
def schedule := 0x1002000001000001002000000000001000000000000000000000000001002000000001002000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 66, 68, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 66, 68, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 3882 (start 23) gridSmall72x25631 := runSmall72x25631

theorem grid : Lift.gate 72 15 23 frame split 26124
    (Carrier.stop 72 schedule gridSmall72x25631) = true := by decide +kernel

theorem entered : Lift.Entry rule 26124 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 26124 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=26124) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (26124+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=26124) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 26124 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x25631
