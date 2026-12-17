import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x252347 55 0x100000000000100200300000100000100200000000100200300400500600700800900a00b000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 34 "" 16384 42821
#last_grid gridSmall55x252347 runSmall55x252347

namespace Small55x252347
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 40, 41, 44, 46, 50, 51, 52, 54]
def split : Second.Split 4 := ⟨0,0,1,1,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(82,-8),.east⟩
def schedule := 0x100000000000100200300000100000100200000000100200300400500600700800900a00b000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 40, 41, 44, 46, 50, 51, 52, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 40, 41, 44, 46, 50, 51, 52, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 42821 (start 34) gridSmall55x252347 := runSmall55x252347

theorem grid : Lift.gate 55 39 34 frame split 252680
    (Carrier.stop 55 schedule gridSmall55x252347) = true := by decide +kernel

theorem entered : Lift.Entry rule 252680 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 252680 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=252680) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (252680+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=252680) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 252680 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x252347
