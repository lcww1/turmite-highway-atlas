import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x14456 88 0x1000001000001002003000001000001002000001002000001000000000000001000000001002003000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 12 "" 16384 1585
#last_grid gridSmall88x14456 runSmall88x14456

namespace Small88x14456
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 63, 64, 66, 67, 68, 69, 71, 74, 77, 79, 83, 85, 87]
def split : Second.Split 8 := ⟨2,3,7,3,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x1000001000001002003000001000001002000001002000001000000000000001000000001002003000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 63, 64, 66, 67, 68, 69, 71, 74, 77, 79, 83, 85, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 63, 64, 66, 67, 68, 69, 71, 74, 77, 79, 83, 85, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 1585 (start 12) gridSmall88x14456 := runSmall88x14456

theorem grid : Lift.gate 88 19 12 frame split 15008
    (Carrier.stop 88 schedule gridSmall88x14456) = true := by decide +kernel

theorem entered : Lift.Entry rule 15008 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 15008 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=15008) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (15008+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=15008) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 15008 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x14456
