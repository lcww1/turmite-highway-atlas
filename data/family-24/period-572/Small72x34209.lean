import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x34209 72 0x7008000000001000000000000001002000000001002000001002003000000001000000000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 25 "" 16384 5345
#last_grid gridSmall72x34209 runSmall72x34209

namespace Small72x34209
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 46, 47, 48, 49, 51, 52, 56, 59, 60, 63, 64, 65, 66, 68, 69]
def split : Second.Split 6 := ⟨2,3,5,1,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,2),.east⟩
def schedule := 0x7008000000001000000000000001002000000001002000001002003000000001000000000000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 48, 49, 51, 52, 56, 59, 60, 63, 64, 65, 66, 68, 69]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 46, 47, 48, 49, 51, 52, 56, 59, 60, 63, 64, 65, 66, 68, 69]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 5345 (start 25) gridSmall72x34209 := runSmall72x34209

theorem grid : Lift.gate 72 29 25 frame split 34648
    (Carrier.stop 72 schedule gridSmall72x34209) = true := by decide +kernel

theorem entered : Lift.Entry rule 34648 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 34648 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=34648) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (34648+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=34648) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 34648 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x34209
