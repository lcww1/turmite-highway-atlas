import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x90221 61 0x6007008009000001000000001000000001000000001000001000000001000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 38 "" 16384 17724
#last_grid gridSmall61x90221 runSmall61x90221

namespace Small61x90221
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 40, 42, 43, 45, 47, 48, 50, 51, 53, 54, 56]
def split : Second.Split 5 := ⟨2,0,3,0,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-26,36),.west⟩
def schedule := 0x6007008009000001000000001000000001000000001000001000000001000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 40, 42, 43, 45, 47, 48, 50, 51, 53, 54, 56]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 40, 42, 43, 45, 47, 48, 50, 51, 53, 54, 56]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 17724 (start 38) gridSmall61x90221 := runSmall61x90221

theorem grid : Lift.gate 61 15 38 frame split 90680
    (Carrier.stop 61 schedule gridSmall61x90221) = true := by decide +kernel

theorem entered : Lift.Entry rule 90680 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 90680 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=90680) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (90680+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=90680) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 90680 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x90221
