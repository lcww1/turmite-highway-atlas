import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x20333 88 0x9000001002003004000000001000000000001000001002000001002000001000000000001002003004000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 13 "" 16384 2630
#last_grid gridSmall88x20333 runSmall88x20333

namespace Small88x20333
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 64, 65, 66, 68, 71, 74, 76, 77, 78, 80, 81, 86]
def split : Second.Split 8 := ⟨1,6,1,4,0,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0x9000001002003004000000001000000000001000001002000001002000001000000000001002003004000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 64, 65, 66, 68, 71, 74, 76, 77, 78, 80, 81, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 64, 65, 66, 68, 71, 74, 76, 77, 78, 80, 81, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2630 (start 13) gridSmall88x20333 := runSmall88x20333

theorem grid : Lift.gate 88 20 13 frame split 20870
    (Carrier.stop 88 schedule gridSmall88x20333) = true := by decide +kernel

theorem entered : Lift.Entry rule 20870 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 20870 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=20870) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (20870+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=20870) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 20870 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x20333
