import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall53x1062774 53 0x1000000000000001000001002000000000000000001002000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 68 "" 16384 331134
#last_grid gridSmall53x1062774 runSmall53x1062774

namespace Small53x1062774
def rule := Lift.literal 52 [4, 10, 16, 22, 28, 33, 34, 37, 38, 39, 40, 41, 44, 46, 47, 48, 49, 51, 52]
def split : Second.Split 4 := ⟨1,2,1,0,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-67),.east⟩
def schedule := 0x1000000000000001000001002000000000000000001002000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 53 schedule :=
  Lift.checked (k:=52) (rs:=[4, 10, 16, 22, 28, 33, 34, 37, 38, 39, 40, 41, 44, 46, 47, 48, 49, 51, 52]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=52) (rs:=[4, 10, 16, 22, 28, 33, 34, 37, 38, 39, 40, 41, 44, 46, 47, 48, 49, 51, 52]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 53 schedule 331134 (start 68) gridSmall53x1062774 := runSmall53x1062774

theorem grid : Lift.gate 53 15 68 frame split 1063078
    (Carrier.stop 53 schedule gridSmall53x1062774) = true := by decide +kernel

theorem entered : Lift.Entry rule 1063078 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 1063078 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=1063078) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (1063078+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=1063078) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 1063078 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small53x1062774
