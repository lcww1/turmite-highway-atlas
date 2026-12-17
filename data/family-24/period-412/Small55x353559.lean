import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x353559 55 0x5000001002003004000001002000000000000000000001000001000000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 76 "" 16384 97367
#last_grid gridSmall55x353559 runSmall55x353559

namespace Small55x353559
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 48, 53]
def split : Second.Split 4 := ⟨0,0,0,1,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,-38),.east⟩
def schedule := 0x5000001002003004000001002000000000000000000001000001000000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 48, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 48, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 97367 (start 76) gridSmall55x353559 := runSmall55x353559

theorem grid : Lift.gate 55 25 76 frame split 353912
    (Carrier.stop 55 schedule gridSmall55x353559) = true := by decide +kernel

theorem entered : Lift.Entry rule 353912 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 353912 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=353912) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (353912+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=353912) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 353912 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x353559
