import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x27420 72 0x1002000000001000000001002003004005006000000000000000001002003004000000001002003004005006007008000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 22 "" 16384 3740
#last_grid gridSmall72x27420 runSmall72x27420

namespace Small72x27420
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 47, 48, 53, 54, 55, 56, 57, 64, 65, 67, 68, 71]
def split : Second.Split 6 := ⟨1,3,0,2,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-12),.south⟩
def schedule := 0x1002000000001000000001002003004005006000000000000000001002003004000000001002003004005006007008000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 47, 48, 53, 54, 55, 56, 57, 64, 65, 67, 68, 71]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 47, 48, 53, 54, 55, 56, 57, 64, 65, 67, 68, 71]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 3740 (start 22) gridSmall72x27420 := runSmall72x27420

theorem grid : Lift.gate 72 13 22 frame split 27845
    (Carrier.stop 72 schedule gridSmall72x27420) = true := by decide +kernel

theorem entered : Lift.Entry rule 27845 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 27845 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=27845) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (27845+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=27845) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 27845 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x27420
