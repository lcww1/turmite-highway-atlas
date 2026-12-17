import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x24051 72 0x7000001002003004000001000001002003000000000001002000001000000001002003004000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 16 "" 16384 3529
#last_grid gridSmall72x24051 runSmall72x24051

namespace Small72x24051
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 51, 52, 54, 57, 58, 59, 63, 65, 70]
def split : Second.Split 6 := ⟨2,0,6,1,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,13),.west⟩
def schedule := 0x7000001002003004000001000001002003000000000001002000001000000001002003004000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 51, 52, 54, 57, 58, 59, 63, 65, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 51, 52, 54, 57, 58, 59, 63, 65, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 3529 (start 16) gridSmall72x24051 := runSmall72x24051

theorem grid : Lift.gate 72 15 16 frame split 24170
    (Carrier.stop 72 schedule gridSmall72x24051) = true := by decide +kernel

theorem entered : Lift.Entry rule 24170 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 24170 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=24170) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (24170+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=24170) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 24170 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x24051
