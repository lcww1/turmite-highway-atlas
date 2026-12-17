import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall52x62439 52 0x1002000001002003004005000000001002000000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 40 "" 16384 12309
#last_grid gridSmall52x62439 runSmall52x62439

namespace Small52x62439
def rule := Lift.literal 51 [4, 10, 16, 22, 28, 33, 35, 37, 38, 41, 42, 48, 51]
def split : Second.Split 4 := ⟨0,2,4,1,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-8),.east⟩
def schedule := 0x1002000001002003004005000000001002000000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 52 schedule :=
  Lift.checked (k:=51) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 38, 41, 42, 48, 51]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=51) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 38, 41, 42, 48, 51]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 52 schedule 12309 (start 40) gridSmall52x62439 := runSmall52x62439

theorem grid : Lift.gate 52 34 40 frame split 62788
    (Carrier.stop 52 schedule gridSmall52x62439) = true := by decide +kernel

theorem entered : Lift.Entry rule 62788 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 62788 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=62788) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (62788+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=62788) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 62788 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small52x62439
