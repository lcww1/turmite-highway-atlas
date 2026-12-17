import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x100660 55 0x1002000001002003004000001002000001002003004000000000000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 34 "" 16384 21812
#last_grid gridSmall55x100660 runSmall55x100660

namespace Small55x100660
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 35, 36, 37, 38, 43, 46, 51, 54]
def split : Second.Split 4 := ⟨1,0,0,0,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-23,-16),.south⟩
def schedule := 0x1002000001002003004000001002000001002003004000000000000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 35, 36, 37, 38, 43, 46, 51, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 35, 36, 37, 38, 43, 46, 51, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 21812 (start 34) gridSmall55x100660 := runSmall55x100660

theorem grid : Lift.gate 55 19 34 frame split 100985
    (Carrier.stop 55 schedule gridSmall55x100660) = true := by decide +kernel

theorem entered : Lift.Entry rule 100985 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 100985 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=100985) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (100985+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=100985) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 100985 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x100660
