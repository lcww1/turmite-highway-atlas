import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x13607 88 0x1002000001000000001000000000001002000001002003000001002003000001000001002003004000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1335
#last_grid gridSmall88x13607 runSmall88x13607

namespace Small88x13607
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 64, 66, 70, 74, 77, 78, 79, 81, 82, 84, 87]
def split : Second.Split 8 := ⟨2,6,7,3,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x1002000001000000001000000000001002000001002003000001002003000001000001002003004000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 64, 66, 70, 74, 77, 78, 79, 81, 82, 84, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 64, 66, 70, 74, 77, 78, 79, 81, 82, 84, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 1335 (start 11) gridSmall88x13607 := runSmall88x13607

theorem grid : Lift.gate 88 21 11 frame split 14136
    (Carrier.stop 88 schedule gridSmall88x13607) = true := by decide +kernel

theorem entered : Lift.Entry rule 14136 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 14136 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=14136) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (14136+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=14136) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 14136 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x13607
