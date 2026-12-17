import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall73x78819 73 0x1000000001000001000000000000000001000001002003004000000000001000000000001002000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 20 "" 16384 15573
#last_grid gridSmall73x78819 runSmall73x78819

namespace Small73x78819
def rule := Lift.literal 72 [6, 14, 22, 30, 38, 45, 48, 49, 50, 52, 53, 54, 59, 61, 62, 63, 64, 65, 67, 69, 70, 72]
def split : Second.Split 6 := ⟨2,3,4,1,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-33),.south⟩
def schedule := 0x1000000001000001000000000000000001000001002003004000000000001000000000001002000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 73 schedule :=
  Lift.checked (k:=72) (rs:=[6, 14, 22, 30, 38, 45, 48, 49, 50, 52, 53, 54, 59, 61, 62, 63, 64, 65, 67, 69, 70, 72]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=72) (rs:=[6, 14, 22, 30, 38, 45, 48, 49, 50, 52, 53, 54, 59, 61, 62, 63, 64, 65, 67, 69, 70, 72]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 73 schedule 15573 (start 20) gridSmall73x78819 := runSmall73x78819

theorem grid : Lift.gate 73 13 20 frame split 79235
    (Carrier.stop 73 schedule gridSmall73x78819) = true := by decide +kernel

theorem entered : Lift.Entry rule 79235 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 79235 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=79235) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (79235+i)) 572 (-2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=79235) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 79235 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small73x78819
