import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall53x146945 53 0x5006007008000001000000001002003004000000000001000000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 49 "" 16384 32036
#last_grid gridSmall53x146945 runSmall53x146945

namespace Small53x146945
def rule := Lift.literal 52 [4, 10, 16, 22, 28, 34, 35, 36, 38, 39, 40, 45, 46, 48]
def split : Second.Split 4 := ⟨0,1,3,1,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(31,-11),.east⟩
def schedule := 0x5006007008000001000000001002003004000000000001000000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 53 schedule :=
  Lift.checked (k:=52) (rs:=[4, 10, 16, 22, 28, 34, 35, 36, 38, 39, 40, 45, 46, 48]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=52) (rs:=[4, 10, 16, 22, 28, 34, 35, 36, 38, 39, 40, 45, 46, 48]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 53 schedule 32036 (start 49) gridSmall53x146945 := runSmall53x146945

theorem grid : Lift.gate 53 41 49 frame split 147258
    (Carrier.stop 53 schedule gridSmall53x146945) = true := by decide +kernel

theorem entered : Lift.Entry rule 147258 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 147258 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=147258) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (147258+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=147258) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 147258 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small53x146945
