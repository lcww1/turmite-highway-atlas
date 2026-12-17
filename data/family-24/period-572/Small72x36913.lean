import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x36913 72 0x7008000001002000000001000000000000001002000001002000000000000001002000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 20 "" 16384 6210
#last_grid gridSmall72x36913 runSmall72x36913

namespace Small72x36913
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 48, 51, 52, 53, 54, 57, 60, 61, 62, 63, 65, 66, 69]
def split : Second.Split 6 := ⟨0,0,3,3,4,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-15),.east⟩
def schedule := 0x7008000001002000000001000000000000001002000001002000000000000001002000001000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 51, 52, 53, 54, 57, 60, 61, 62, 63, 65, 66, 69]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 48, 51, 52, 53, 54, 57, 60, 61, 62, 63, 65, 66, 69]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 6210 (start 20) gridSmall72x36913 := runSmall72x36913

theorem grid : Lift.gate 72 15 20 frame split 37406
    (Carrier.stop 72 schedule gridSmall72x36913) = true := by decide +kernel

theorem entered : Lift.Entry rule 37406 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 37406 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=37406) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (37406+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=37406) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 37406 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x36913
