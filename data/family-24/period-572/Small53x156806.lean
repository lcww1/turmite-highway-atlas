import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall53x156806 53 0x5000001002000001002003004000000000000000000000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 49 "" 16384 36956
#last_grid gridSmall53x156806 runSmall53x156806

namespace Small53x156806
def rule := Lift.literal 52 [4, 10, 16, 22, 28, 33, 35, 37, 38, 39, 40, 41, 42, 43, 48, 51]
def split : Second.Split 4 := ⟨1,1,3,0,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-35,-32),.south⟩
def schedule := 0x5000001002000001002003004000000000000000000000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 53 schedule :=
  Lift.checked (k:=52) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 38, 39, 40, 41, 42, 43, 48, 51]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=52) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 38, 39, 40, 41, 42, 43, 48, 51]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 53 schedule 36956 (start 49) gridSmall53x156806 := runSmall53x156806

theorem grid : Lift.gate 53 22 49 frame split 156901
    (Carrier.stop 53 schedule gridSmall53x156806) = true := by decide +kernel

theorem entered : Lift.Entry rule 156901 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 156901 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=156901) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (156901+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=156901) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 156901 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small53x156806
