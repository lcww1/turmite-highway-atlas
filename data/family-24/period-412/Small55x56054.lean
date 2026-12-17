import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x56054 55 0x1002003004000001002003004000000000001000000000001000001002003004005006007000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 34 "" 16384 11300
#last_grid gridSmall55x56054 runSmall55x56054

namespace Small55x56054
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 36, 38, 39, 40, 42, 43, 44, 49, 54]
def split : Second.Split 4 := ⟨1,0,4,0,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,25),.north⟩
def schedule := 0x1002003004000001002003004000000000001000000000001000001002003004005006007000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 36, 38, 39, 40, 42, 43, 44, 49, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 36, 38, 39, 40, 42, 43, 44, 49, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 11300 (start 34) gridSmall55x56054 := runSmall55x56054

theorem grid : Lift.gate 55 16 34 frame split 56379
    (Carrier.stop 55 schedule gridSmall55x56054) = true := by decide +kernel

theorem entered : Lift.Entry rule 56379 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 56379 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=56379) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (56379+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=56379) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 56379 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x56054
