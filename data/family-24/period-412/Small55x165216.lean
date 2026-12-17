import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x165216 55 0x5006007000000000000001000001002000000000000000000000001000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 33 "" 16384 41653
#last_grid gridSmall55x165216 runSmall55x165216

namespace Small55x165216
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 35, 37, 38, 39, 40, 41, 42, 43, 46, 48, 49, 50, 51]
def split : Second.Split 4 := ⟨1,0,3,0,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-26,-23),.south⟩
def schedule := 0x5006007000000000000001000001002000000000000000000000001000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 35, 37, 38, 39, 40, 41, 42, 43, 46, 48, 49, 50, 51]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 35, 37, 38, 39, 40, 41, 42, 43, 46, 48, 49, 50, 51]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 41653 (start 33) gridSmall55x165216 := runSmall55x165216

theorem grid : Lift.gate 55 44 33 frame split 165595
    (Carrier.stop 55 schedule gridSmall55x165216) = true := by decide +kernel

theorem entered : Lift.Entry rule 165595 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 165595 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=165595) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (165595+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=165595) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 165595 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x165216
