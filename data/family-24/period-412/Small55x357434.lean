import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x357434 55 0x1000000000001002000001000000000001000000000000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 52 "" 16384 104934
#last_grid gridSmall55x357434 runSmall55x357434

namespace Small55x357434
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 35, 37, 38, 39, 40, 42, 43, 44, 46, 49, 50, 51, 53, 54]
def split : Second.Split 4 := ⟨1,1,3,0,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-45,-4),.south⟩
def schedule := 0x1000000000001002000001000000000001000000000000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 38, 39, 40, 42, 43, 44, 46, 49, 50, 51, 53, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 38, 39, 40, 42, 43, 44, 46, 49, 50, 51, 53, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 104934 (start 52) gridSmall55x357434 := runSmall55x357434

theorem grid : Lift.gate 55 62 52 frame split 357529
    (Carrier.stop 55 schedule gridSmall55x357434) = true := by decide +kernel

theorem entered : Lift.Entry rule 357529 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 357529 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=357529) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (357529+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=357529) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 357529 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x357434
