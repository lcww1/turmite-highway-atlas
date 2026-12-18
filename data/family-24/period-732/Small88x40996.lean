import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x40996 88 0x900a000001000001000001000000000000000000000001000000000000001000000001000000001002000000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 24 "" 16384 5920
#last_grid gridSmall88x40996 runSmall88x40996

namespace Small88x40996
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 58, 59, 62, 63, 65, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 83, 85]
def split : Second.Split 8 := ⟨1,6,0,4,0,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-23),.east⟩
def schedule := 0x900a000001000001000001000000000000000000000001000000000000001000000001000000001002000000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 59, 62, 63, 65, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 83, 85]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 59, 62, 63, 65, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 83, 85]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 5920 (start 24) gridSmall88x40996 := runSmall88x40996

theorem grid : Lift.gate 88 15 24 frame split 41626
    (Carrier.stop 88 schedule gridSmall88x40996) = true := by decide +kernel

theorem entered : Lift.Entry rule 41626 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 41626 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=41626) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (41626+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=41626) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 41626 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x40996
