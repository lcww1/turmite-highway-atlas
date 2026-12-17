import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x162308 55 0x5000001000000000001000000001000001000001002000000000001002000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 51 "" 16384 39572
#last_grid gridSmall55x162308 runSmall55x162308

namespace Small55x162308
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 34, 37, 38, 39, 42, 44, 46, 47, 49, 50, 51, 53]
def split : Second.Split 4 := ⟨0,1,0,1,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-32,33),.north⟩
def schedule := 0x5000001000000000001000000001000001000001002000000000001002000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 34, 37, 38, 39, 42, 44, 46, 47, 49, 50, 51, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 34, 37, 38, 39, 42, 44, 46, 47, 49, 50, 51, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 39572 (start 51) gridSmall55x162308 := runSmall55x162308

theorem grid : Lift.gate 55 13 51 frame split 162619
    (Carrier.stop 55 schedule gridSmall55x162308) = true := by decide +kernel

theorem entered : Lift.Entry rule 162619 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 162619 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=162619) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (162619+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=162619) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 162619 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x162308
