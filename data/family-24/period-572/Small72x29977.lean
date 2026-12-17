import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x29977 72 0x7000001002000000000001002003004000001002003004005006007008000000001000000001002003004005006007008000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 23 "" 16384 3846
#last_grid gridSmall72x29977 runSmall72x29977

namespace Small72x29977
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 47, 48, 50, 51, 60, 65, 66, 67, 70]
def split : Second.Split 6 := ⟨1,1,5,2,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(4,34),.west⟩
def schedule := 0x7000001002000000000001002003004000001002003004005006007008000000001000000001002003004005006007008000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 47, 48, 50, 51, 60, 65, 66, 67, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 47, 48, 50, 51, 60, 65, 66, 67, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 3846 (start 23) gridSmall72x29977 := runSmall72x29977

theorem grid : Lift.gate 72 15 23 frame split 30416
    (Carrier.stop 72 schedule gridSmall72x29977) = true := by decide +kernel

theorem entered : Lift.Entry rule 30416 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 30416 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=30416) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (30416+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=30416) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 30416 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x29977
