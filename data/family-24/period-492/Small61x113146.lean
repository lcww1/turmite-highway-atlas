import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x113146 61 0x6000001002000000000000000001002003004005006000000001002003000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 33 "" 16384 20313
#last_grid gridSmall61x113146 runSmall61x113146

namespace Small61x113146
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 40, 44, 45, 52, 53, 54, 55, 56, 59]
def split : Second.Split 5 := ⟨0,2,3,2,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-26,-33),.south⟩
def schedule := 0x6000001002000000000000000001002003004005006000000001002003000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 40, 44, 45, 52, 53, 54, 55, 56, 59]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 40, 44, 45, 52, 53, 54, 55, 56, 59]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 20313 (start 33) gridSmall61x113146 := runSmall61x113146

theorem grid : Lift.gate 61 13 33 frame split 113567
    (Carrier.stop 61 schedule gridSmall61x113146) = true := by decide +kernel

theorem entered : Lift.Entry rule 113567 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 113567 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=113567) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (113567+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=113567) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 113567 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x113146
