import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x15432 88 0x1002003004000001000001000001002000000001002000001000000001002003000000001002000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1647
#last_grid gridSmall88x15432 runSmall88x15432

namespace Small88x15432
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 67, 68, 70, 73, 74, 77, 79, 81, 86, 87]
def split : Second.Split 8 := ⟨2,4,7,3,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x1002003004000001000001000001002000000001002000001000000001002003000000001002000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 67, 68, 70, 73, 74, 77, 79, 81, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 67, 68, 70, 73, 74, 77, 79, 81, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 1647 (start 11) gridSmall88x15432 := runSmall88x15432

theorem grid : Lift.gate 88 19 11 frame split 15976
    (Carrier.stop 88 schedule gridSmall88x15432) = true := by decide +kernel

theorem entered : Lift.Entry rule 15976 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 15976 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=15976) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (15976+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=15976) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 15976 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x15432
