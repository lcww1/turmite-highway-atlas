import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x296343 55 0x1000000000001000001000000001002003000001002003004005006000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 46 "" 16384 67186
#last_grid gridSmall55x296343 runSmall55x296343

namespace Small55x296343
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 34, 41, 45, 46, 48, 50, 51, 52, 54]
def split : Second.Split 4 := ⟨0,2,0,1,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(42,27),.north⟩
def schedule := 0x1000000000001000001000000001002003000001002003004005006000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 41, 45, 46, 48, 50, 51, 52, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 41, 45, 46, 48, 50, 51, 52, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 67186 (start 46) gridSmall55x296343 := runSmall55x296343

theorem grid : Lift.gate 55 36 46 frame split 296651
    (Carrier.stop 55 schedule gridSmall55x296343) = true := by decide +kernel

theorem entered : Lift.Entry rule 296651 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 296651 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=296651) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (296651+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=296651) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 296651 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x296343
