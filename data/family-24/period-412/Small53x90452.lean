import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall53x90452 53 0x5000001002000000001000001000000001002003004000001000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 45 "" 16384 17877
#last_grid gridSmall53x90452 runSmall53x90452

namespace Small53x90452
def rule := Lift.literal 52 [4, 10, 16, 22, 28, 35, 37, 42, 43, 45, 47, 48, 51]
def split : Second.Split 4 := ⟨0,0,1,1,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,8),.north⟩
def schedule := 0x5000001002000000001000001000000001002003004000001000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 53 schedule :=
  Lift.checked (k:=52) (rs:=[4, 10, 16, 22, 28, 35, 37, 42, 43, 45, 47, 48, 51]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=52) (rs:=[4, 10, 16, 22, 28, 35, 37, 42, 43, 45, 47, 48, 51]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 53 schedule 17877 (start 45) gridSmall53x90452 := runSmall53x90452

theorem grid : Lift.gate 53 38 45 frame split 90785
    (Carrier.stop 53 schedule gridSmall53x90452) = true := by decide +kernel

theorem entered : Lift.Entry rule 90785 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 90785 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=90785) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (90785+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=90785) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 90785 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small53x90452
