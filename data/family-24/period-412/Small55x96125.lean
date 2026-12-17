import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x96125 55 0x5006007000000001000000000000001002003000001000000001002003004005006007008009000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 61 "" 16384 18582
#last_grid gridSmall55x96125 runSmall55x96125

namespace Small55x96125
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 38, 39, 41, 45, 46, 47, 48, 50, 51]
def split : Second.Split 4 := ⟨0,1,4,1,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-39,-27),.east⟩
def schedule := 0x5006007000000001000000000000001002003000001000000001002003004005006007008009000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 38, 39, 41, 45, 46, 47, 48, 50, 51]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 38, 39, 41, 45, 46, 47, 48, 50, 51]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 18582 (start 61) gridSmall55x96125 := runSmall55x96125

theorem grid : Lift.gate 55 14 61 frame split 96478
    (Carrier.stop 55 schedule gridSmall55x96125) = true := by decide +kernel

theorem entered : Lift.Entry rule 96478 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 96478 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=96478) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (96478+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=96478) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 96478 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x96125
