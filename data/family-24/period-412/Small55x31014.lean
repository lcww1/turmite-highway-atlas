import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x31014 55 0x1002003000001002000001000001002003000000001000000000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 34 "" 16384 6480
#last_grid gridSmall55x31014 runSmall55x31014

namespace Small55x31014
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 39, 40, 44, 46, 49, 53, 54]
def split : Second.Split 4 := ⟨1,1,2,0,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-22),.south⟩
def schedule := 0x1002003000001002000001000001002003000000001000000000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 39, 40, 44, 46, 49, 53, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 39, 40, 44, 46, 49, 53, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 6480 (start 34) gridSmall55x31014 := runSmall55x31014

theorem grid : Lift.gate 55 14 34 frame split 31117
    (Carrier.stop 55 schedule gridSmall55x31014) = true := by decide +kernel

theorem entered : Lift.Entry rule 31117 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 31117 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=31117) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (31117+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=31117) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 31117 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x31014
