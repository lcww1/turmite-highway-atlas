import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x26853 72 0x7008009000001002003000001002003000001002003004000000001002000000001002000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 20 "" 16384 3419
#last_grid gridSmall72x26853 runSmall72x26853

namespace Small72x26853
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 47, 50, 51, 54, 55, 60, 64, 68]
def split : Second.Split 6 := ⟨1,4,4,2,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-24),.east⟩
def schedule := 0x7008009000001002003000001002003000001002003004000000001002000000001002000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 50, 51, 54, 55, 60, 64, 68]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 50, 51, 54, 55, 60, 64, 68]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 3419 (start 20) gridSmall72x26853 := runSmall72x26853

theorem grid : Lift.gate 72 15 20 frame split 27268
    (Carrier.stop 72 schedule gridSmall72x26853) = true := by decide +kernel

theorem entered : Lift.Entry rule 27268 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 27268 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=27268) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (27268+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=27268) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 27268 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x26853
