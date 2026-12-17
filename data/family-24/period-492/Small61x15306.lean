import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x15306 61 0x1002000001000000001000001000000000000000001002003000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 19 "" 16384 2507
#last_grid gridSmall61x15306 runSmall61x15306

namespace Small61x15306
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 39, 42, 46, 47, 48, 49, 50, 52, 54, 55, 57, 60]
def split : Second.Split 5 := ⟨1,3,1,1,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-1),.west⟩
def schedule := 0x1002000001000000001000001000000000000000001002003000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 42, 46, 47, 48, 49, 50, 52, 54, 55, 57, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 42, 46, 47, 48, 49, 50, 52, 54, 55, 57, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 2507 (start 19) gridSmall61x15306 := runSmall61x15306

theorem grid : Lift.gate 61 28 19 frame split 15662
    (Carrier.stop 61 schedule gridSmall61x15306) = true := by decide +kernel

theorem entered : Lift.Entry rule 15662 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 15662 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=15662) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (15662+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=15662) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 15662 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x15306
