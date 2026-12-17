import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x297892 55 0x500600000100200300400000100200300400000100200000100200300400500600700800900a000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 73 "" 16384 46455
#last_grid gridSmall55x297892 runSmall55x297892

namespace Small55x297892
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 39, 42, 47, 52]
def split : Second.Split 4 := ⟨1,1,4,0,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-44,-31),.south⟩
def schedule := 0x500600000100200300400000100200300400000100200000100200300400500600700800900a000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 39, 42, 47, 52]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 39, 42, 47, 52]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 46455 (start 73) gridSmall55x297892 := runSmall55x297892

theorem grid : Lift.gate 55 27 73 frame split 298015
    (Carrier.stop 55 schedule gridSmall55x297892) = true := by decide +kernel

theorem entered : Lift.Entry rule 298015 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 298015 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=298015) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (298015+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=298015) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 298015 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x297892
