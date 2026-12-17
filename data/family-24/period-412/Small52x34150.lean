import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall52x34150 52 0x1002003004005000000000000001000000000000001002003000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 27 "" 16384 6734
#last_grid gridSmall52x34150 runSmall52x34150

namespace Small52x34150
def rule := Lift.literal 51 [4, 10, 16, 22, 28, 33, 37, 38, 39, 40, 42, 43, 44, 45, 51]
def split : Second.Split 4 := ⟨0,0,4,1,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-14),.south⟩
def schedule := 0x1002003004005000000000000001000000000000001002003000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 52 schedule :=
  Lift.checked (k:=51) (rs:=[4, 10, 16, 22, 28, 33, 37, 38, 39, 40, 42, 43, 44, 45, 51]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=51) (rs:=[4, 10, 16, 22, 28, 33, 37, 38, 39, 40, 42, 43, 44, 45, 51]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 52 schedule 6734 (start 27) gridSmall52x34150 := runSmall52x34150

theorem grid : Lift.gate 52 18 27 frame split 34649
    (Carrier.stop 52 schedule gridSmall52x34150) = true := by decide +kernel

theorem entered : Lift.Entry rule 34649 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 34649 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=34649) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (34649+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=34649) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 34649 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small52x34150
