import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x28501 82 0x1000000000001000000001002003000001000001000001002003000001000001000001000000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 17 "" 16384 4155
#last_grid gridSmall82x28501 runSmall82x28501

namespace Small82x28501
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 55, 56, 58, 60, 62, 66, 68, 70, 74, 75, 77, 78, 79, 81]
def split : Second.Split 7 := ⟨3,4,2,1,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0x1000000000001000000001002003000001000001000001002003000001000001000001000000001002000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 56, 58, 60, 62, 66, 68, 70, 74, 75, 77, 78, 79, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 55, 56, 58, 60, 62, 66, 68, 70, 74, 75, 77, 78, 79, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 4155 (start 17) gridSmall82x28501 := runSmall82x28501

theorem grid : Lift.gate 82 14 17 frame split 28975
    (Carrier.stop 82 schedule gridSmall82x28501) = true := by decide +kernel

theorem entered : Lift.Entry rule 28975 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 28975 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=28975) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (28975+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=28975) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 28975 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x28501
