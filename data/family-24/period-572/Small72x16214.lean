import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x16214 72 0x1002000000000001000000000001002000000001002003000000001000001000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 20 "" 16384 2186
#last_grid gridSmall72x16214 runSmall72x16214

namespace Small72x16214
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 48, 50, 52, 53, 57, 58, 61, 62, 63, 65, 66, 67, 70, 71]
def split : Second.Split 6 := ⟨3,3,2,0,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-12),.south⟩
def schedule := 0x1002000000000001000000000001002000000001002003000000001000001000001000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 48, 50, 52, 53, 57, 58, 61, 62, 63, 65, 66, 67, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 48, 50, 52, 53, 57, 58, 61, 62, 63, 65, 66, 67, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 2186 (start 20) gridSmall72x16214 := runSmall72x16214

theorem grid : Lift.gate 72 15 20 frame split 16409
    (Carrier.stop 72 schedule gridSmall72x16214) = true := by decide +kernel

theorem entered : Lift.Entry rule 16409 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 16409 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=16409) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (16409+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=16409) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 16409 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x16214
