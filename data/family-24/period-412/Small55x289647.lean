import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x289647 55 0x1000001002003000000000000000000001002000000001000001002000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 49 "" 16384 75280
#last_grid gridSmall55x289647 runSmall55x289647

namespace Small55x289647
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 36, 38, 39, 42, 43, 44, 45, 46, 47, 51, 53, 54]
def split : Second.Split 4 := ⟨1,1,2,0,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-28,58),.west⟩
def schedule := 0x1000001002003000000000000000000001002000000001000001002000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 36, 38, 39, 42, 43, 44, 45, 46, 47, 51, 53, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 36, 38, 39, 42, 43, 44, 45, 46, 47, 51, 53, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 75280 (start 49) gridSmall55x289647 := runSmall55x289647

theorem grid : Lift.gate 55 17 49 frame split 289956
    (Carrier.stop 55 schedule gridSmall55x289647) = true := by decide +kernel

theorem entered : Lift.Entry rule 289956 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 289956 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=289956) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (289956+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=289956) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 289956 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x289647
