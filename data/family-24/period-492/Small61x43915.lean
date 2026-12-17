import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x43915 61 0x1002003000000001002003000001002000001000000000000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 29 "" 16384 7796
#last_grid gridSmall61x43915 runSmall61x43915

namespace Small61x43915
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 41, 42, 43, 44, 45, 47, 50, 54, 55, 59, 60]
def split : Second.Split 5 := ⟨0,3,0,2,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,22),.west⟩
def schedule := 0x1002003000000001002003000001002000001000000000000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 41, 42, 43, 44, 45, 47, 50, 54, 55, 59, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 41, 42, 43, 44, 45, 47, 50, 54, 55, 59, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 7796 (start 29) gridSmall61x43915 := runSmall61x43915

theorem grid : Lift.gate 61 15 29 frame split 44336
    (Carrier.stop 61 schedule gridSmall61x43915) = true := by decide +kernel

theorem entered : Lift.Entry rule 44336 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 44336 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=44336) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (44336+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=44336) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 44336 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x43915
