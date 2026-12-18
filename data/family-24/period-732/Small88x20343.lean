import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x20343 88 0x1002000000001000001000001000001000000000000000001002000000000000001002003004000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 2205
#last_grid gridSmall88x20343 runSmall88x20343

namespace Small88x20343
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 60, 65, 66, 67, 68, 71, 72, 73, 74, 75, 77, 79, 81, 83, 84, 87]
def split : Second.Split 8 := ⟨2,0,7,3,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x1002000000001000001000001000001000000000000000001002000000000000001002003004000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 65, 66, 67, 68, 71, 72, 73, 74, 75, 77, 79, 81, 83, 84, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 65, 66, 67, 68, 71, 72, 73, 74, 75, 77, 79, 81, 83, 84, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2205 (start 11) gridSmall88x20343 := runSmall88x20343

theorem grid : Lift.gate 88 21 11 frame split 20920
    (Carrier.stop 88 schedule gridSmall88x20343) = true := by decide +kernel

theorem entered : Lift.Entry rule 20920 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 20920 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=20920) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (20920+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=20920) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 20920 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x20343
