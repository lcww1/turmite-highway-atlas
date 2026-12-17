import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x34321 55 0x1002000000000001000000001000000001000001000001002003004005006007000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 32 "" 16384 7250
#last_grid gridSmall55x34321 runSmall55x34321

namespace Small55x34321
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 36, 38, 40, 41, 43, 44, 46, 47, 48, 51, 52, 53, 54]
def split : Second.Split 4 := ⟨0,2,3,1,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-20,20),.west⟩
def schedule := 0x1002000000000001000000001000000001000001000001002003004005006007000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 36, 38, 40, 41, 43, 44, 46, 47, 48, 51, 52, 53, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 36, 38, 40, 41, 43, 44, 46, 47, 48, 51, 52, 53, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 7250 (start 32) gridSmall55x34321 := runSmall55x34321

theorem grid : Lift.gate 55 15 32 frame split 34624
    (Carrier.stop 55 schedule gridSmall55x34321) = true := by decide +kernel

theorem entered : Lift.Entry rule 34624 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 34624 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=34624) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (34624+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=34624) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 34624 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x34321
