import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x194095 54 0x1000001002000000000001002003004005000001002003004005006007008009000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 47 "" 16384 37681
#last_grid gridSmall54x194095 runSmall54x194095

namespace Small54x194095
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 38, 44, 45, 46, 49, 51, 52, 53]
def split : Second.Split 4 := ⟨1,0,4,0,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(2,-36),.east⟩
def schedule := 0x1000001002000000000001002003004005000001002003004005006007008009000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 38, 44, 45, 46, 49, 51, 52, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 38, 44, 45, 46, 49, 51, 52, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 37681 (start 47) gridSmall54x194095 := runSmall54x194095

theorem grid : Lift.gate 54 15 47 frame split 194420
    (Carrier.stop 54 schedule gridSmall54x194095) = true := by decide +kernel

theorem entered : Lift.Entry rule 194420 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 194420 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=194420) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (194420+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=194420) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 194420 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x194095
