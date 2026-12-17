import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x37761 72 0x1002000000000000000001000000000001002000000000000001002003000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 30 "" 16384 6548
#last_grid gridSmall72x37761 runSmall72x37761

namespace Small72x37761
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 47, 51, 52, 53, 54, 57, 58, 59, 61, 62, 63, 64, 65, 68, 69, 70, 71]
def split : Second.Split 6 := ⟨1,0,1,2,4,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-23,-2),.south⟩
def schedule := 0x1002000000000000000001000000000001002000000000000001002003000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 51, 52, 53, 54, 57, 58, 59, 61, 62, 63, 64, 65, 68, 69, 70, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 51, 52, 53, 54, 57, 58, 59, 61, 62, 63, 64, 65, 68, 69, 70, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 6548 (start 30) gridSmall72x37761 := runSmall72x37761

theorem grid : Lift.gate 72 25 30 frame split 37941
    (Carrier.stop 72 schedule gridSmall72x37761) = true := by decide +kernel

theorem entered : Lift.Entry rule 37941 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 37941 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=37941) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (37941+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=37941) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 37941 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x37761
