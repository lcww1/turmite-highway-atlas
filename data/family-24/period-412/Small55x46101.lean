import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x46101 55 0x1000000001000001002003004005000000001000001002000001000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 21 "" 16384 9530
#last_grid gridSmall55x46101 runSmall55x46101

namespace Small55x46101
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 34, 36, 39, 41, 42, 48, 50, 51, 53, 54]
def split : Second.Split 4 := ⟨1,0,4,0,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,18),.west⟩
def schedule := 0x1000000001000001002003004005000000001000001002000001000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 36, 39, 41, 42, 48, 50, 51, 53, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 36, 39, 41, 42, 48, 50, 51, 53, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 9530 (start 21) gridSmall55x46101 := runSmall55x46101

theorem grid : Lift.gate 55 23 21 frame split 46188
    (Carrier.stop 55 schedule gridSmall55x46101) = true := by decide +kernel

theorem entered : Lift.Entry rule 46188 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 46188 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=46188) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (46188+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=46188) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 46188 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x46101
