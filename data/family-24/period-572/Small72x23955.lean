import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x23955 72 0x1000001002000001002000001000000001002000001002003000001002003004000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 27 "" 16384 3226
#last_grid gridSmall72x23955 runSmall72x23955

namespace Small72x23955
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 47, 52, 56, 59, 60, 62, 65, 68, 70, 71]
def split : Second.Split 6 := ⟨3,3,2,0,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-4),.south⟩
def schedule := 0x1000001002000001002000001000000001002000001002003000001002003004000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 52, 56, 59, 60, 62, 65, 68, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 52, 56, 59, 60, 62, 65, 68, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 3226 (start 27) gridSmall72x23955 := runSmall72x23955

theorem grid : Lift.gate 72 19 27 frame split 24369
    (Carrier.stop 72 schedule gridSmall72x23955) = true := by decide +kernel

theorem entered : Lift.Entry rule 24369 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 24369 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=24369) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (24369+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=24369) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 24369 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x23955
