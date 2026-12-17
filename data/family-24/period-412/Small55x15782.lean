import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x15782 55 0x1002000001000001000001002000001002003000001002000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 25 "" 16384 2761
#last_grid gridSmall55x15782 runSmall55x15782

namespace Small55x15782
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 35, 36, 39, 43, 46, 48, 50, 53, 54]
def split : Second.Split 4 := ⟨0,2,2,1,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-9),.south⟩
def schedule := 0x1002000001000001000001002000001002003000001002000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 35, 36, 39, 43, 46, 48, 50, 53, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 35, 36, 39, 43, 46, 48, 50, 53, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 2761 (start 25) gridSmall55x15782 := runSmall55x15782

theorem grid : Lift.gate 55 17 25 frame split 16095
    (Carrier.stop 55 schedule gridSmall55x15782) = true := by decide +kernel

theorem entered : Lift.Entry rule 16095 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 16095 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=16095) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (16095+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=16095) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 16095 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x15782
