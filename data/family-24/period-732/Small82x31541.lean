import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x31541 82 0x1000000000001002000000001000001000000001000000001002000001000001002000001002003004000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 22 "" 16384 4531
#last_grid gridSmall82x31541 runSmall82x31541

namespace Small82x31541
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 57, 60, 62, 65, 66, 68, 69, 71, 73, 74, 77, 78, 79, 81]
def split : Second.Split 7 := ⟨1,0,1,3,5,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,14),.north⟩
def schedule := 0x1000000000001002000000001000001000000001000000001002000001000001002000001002003004000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 57, 60, 62, 65, 66, 68, 69, 71, 73, 74, 77, 78, 79, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 57, 60, 62, 65, 66, 68, 69, 71, 73, 74, 77, 78, 79, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 4531 (start 22) gridSmall82x31541 := runSmall82x31541

theorem grid : Lift.gate 82 22 22 frame split 31725
    (Carrier.stop 82 schedule gridSmall82x31541) = true := by decide +kernel

theorem entered : Lift.Entry rule 31725 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 31725 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=31725) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (31725+i)) 652 (2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=31725) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 31725 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x31541
