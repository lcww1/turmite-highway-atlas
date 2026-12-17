import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall53x162057 53 0x5006007008009000001002000000001002003000001002003000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 42 "" 16384 30572
#last_grid gridSmall53x162057 runSmall53x162057

namespace Small53x162057
def rule := Lift.literal 52 [4, 10, 16, 22, 28, 34, 35, 39, 43, 44, 47]
def split : Second.Split 4 := ⟨0,2,2,1,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(49,-5),.east⟩
def schedule := 0x5006007008009000001002000000001002003000001002003000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 53 schedule :=
  Lift.checked (k:=52) (rs:=[4, 10, 16, 22, 28, 34, 35, 39, 43, 44, 47]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=52) (rs:=[4, 10, 16, 22, 28, 34, 35, 39, 43, 44, 47]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 53 schedule 30572 (start 42) gridSmall53x162057 := runSmall53x162057

theorem grid : Lift.gate 53 42 42 frame split 162362
    (Carrier.stop 53 schedule gridSmall53x162057) = true := by decide +kernel

theorem entered : Lift.Entry rule 162362 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 162362 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=162362) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (162362+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=162362) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 162362 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small53x162057
