import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x34041 72 0x1002000001000000001000001000000001000001002000001002003000000000000001002003004005006007008009000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 24 "" 16384 4613
#last_grid gridSmall72x34041 runSmall72x34041

namespace Small72x34041
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 48, 49, 50, 51, 55, 58, 60, 61, 63, 65, 66, 68, 71]
def split : Second.Split 6 := ⟨2,2,6,1,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,7),.west⟩
def schedule := 0x1002000001000000001000001000000001000001002000001002003000000000000001002003004005006007008009000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 48, 49, 50, 51, 55, 58, 60, 61, 63, 65, 66, 68, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 48, 49, 50, 51, 55, 58, 60, 61, 63, 65, 66, 68, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 4613 (start 24) gridSmall72x34041 := runSmall72x34041

theorem grid : Lift.gate 72 29 24 frame split 34494
    (Carrier.stop 72 schedule gridSmall72x34041) = true := by decide +kernel

theorem entered : Lift.Entry rule 34494 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 34494 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=34494) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (34494+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=34494) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 34494 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x34041
