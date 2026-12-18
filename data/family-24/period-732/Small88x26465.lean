import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x26465 88 0x9000001000001002000000001000000000000000000001000001000000001000001002000000000000001000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 18 "" 16384 3360
#last_grid gridSmall88x26465 runSmall88x26465

namespace Small88x26465
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 58, 60, 61, 62, 63, 66, 68, 69, 71, 73, 74, 75, 76, 77, 78, 80, 81, 84, 86]
def split : Second.Split 8 := ⟨2,6,2,3,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(5,-17),.east⟩
def schedule := 0x9000001000001002000000001000000000000000000001000001000000001000001002000000000000001000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 60, 61, 62, 63, 66, 68, 69, 71, 73, 74, 75, 76, 77, 78, 80, 81, 84, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 60, 61, 62, 63, 66, 68, 69, 71, 73, 74, 75, 76, 77, 78, 80, 81, 84, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3360 (start 18) gridSmall88x26465 := runSmall88x26465

theorem grid : Lift.gate 88 15 18 frame split 27038
    (Carrier.stop 88 schedule gridSmall88x26465) = true := by decide +kernel

theorem entered : Lift.Entry rule 27038 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 27038 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=27038) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (27038+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=27038) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 27038 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x26465
