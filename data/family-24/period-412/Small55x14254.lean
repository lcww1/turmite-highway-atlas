import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x14254 55 0x5006000001002000000001002000001002003004000001000000001000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 23 "" 16384 2802
#last_grid gridSmall55x14254 runSmall55x14254

namespace Small55x14254
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 34, 35, 37, 38, 40, 45, 48, 49, 52]
def split : Second.Split 4 := ⟨1,2,4,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(5,-17),.east⟩
def schedule := 0x5006000001002000000001002000001002003004000001000000001000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 37, 38, 40, 45, 48, 49, 52]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 37, 38, 40, 45, 48, 49, 52]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 2802 (start 23) gridSmall55x14254 := runSmall55x14254

theorem grid : Lift.gate 55 14 23 frame split 14550
    (Carrier.stop 55 schedule gridSmall55x14254) = true := by decide +kernel

theorem entered : Lift.Entry rule 14550 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 14550 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=14550) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (14550+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=14550) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 14550 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x14254
