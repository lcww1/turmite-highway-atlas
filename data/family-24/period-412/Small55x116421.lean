import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x116421 55 0x1000001002000000001000000001002000001000001002003004000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 34 "" 16384 24551
#last_grid gridSmall55x116421 runSmall55x116421

namespace Small55x116421
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 34, 35, 40, 42, 45, 46, 48, 49, 52, 54]
def split : Second.Split 4 := ⟨1,2,3,0,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(27,8),.north⟩
def schedule := 0x1000001002000000001000000001002000001000001002003004000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 34, 35, 40, 42, 45, 46, 48, 49, 52, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 34, 35, 40, 42, 45, 46, 48, 49, 52, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 24551 (start 34) gridSmall55x116421 := runSmall55x116421

theorem grid : Lift.gate 55 28 34 frame split 116717
    (Carrier.stop 55 schedule gridSmall55x116421) = true := by decide +kernel

theorem entered : Lift.Entry rule 116717 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 116717 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=116717) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (116717+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=116717) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 116717 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x116421
