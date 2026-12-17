import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x57932 61 0x1002000001002003004005000000001000000001002000000001002003000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 32 "" 16384 9961
#last_grid gridSmall61x57932 runSmall61x57932

namespace Small61x57932
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 39, 43, 44, 47, 48, 50, 51, 57, 60]
def split : Second.Split 5 := ⟨2,1,1,0,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-22,-5),.south⟩
def schedule := 0x1002000001002003004005000000001000000001002000000001002003000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 43, 44, 47, 48, 50, 51, 57, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 43, 44, 47, 48, 50, 51, 57, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 9961 (start 32) gridSmall61x57932 := runSmall61x57932

theorem grid : Lift.gate 61 38 32 frame split 58395
    (Carrier.stop 61 schedule gridSmall61x57932) = true := by decide +kernel

theorem entered : Lift.Entry rule 58395 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 58395 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=58395) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (58395+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=58395) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 58395 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x57932
