import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x84420 72 0x100200000000100000100000100200300400000100200300400000000100200300400500600700800900a00b00c00d000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 38 "" 16384 9954
#last_grid gridSmall72x84420 runSmall72x84420

namespace Small72x84420
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 52, 53, 58, 63, 65, 67, 68, 71]
def split : Second.Split 6 := ⟨0,4,3,3,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-31,-6),.south⟩
def schedule := 0x100200000000100000100000100200300400000100200300400000000100200300400500600700800900a00b00c00d000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 52, 53, 58, 63, 65, 67, 68, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 52, 53, 58, 63, 65, 67, 68, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 9954 (start 38) gridSmall72x84420 := runSmall72x84420

theorem grid : Lift.gate 72 29 38 frame split 84873
    (Carrier.stop 72 schedule gridSmall72x84420) = true := by decide +kernel

theorem entered : Lift.Entry rule 84873 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 84873 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=84873) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (84873+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=84873) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 84873 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x84420
