import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x60916 61 0x1002000000001000001000000001000000000001000000001000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 26 "" 16384 13697
#last_grid gridSmall61x60916 runSmall61x60916

namespace Small61x60916
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 39, 40, 41, 42, 44, 45, 47, 48, 49, 51, 52, 54, 56, 57, 60]
def split : Second.Split 5 := ⟨0,1,5,2,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,11),.west⟩
def schedule := 0x1002000000001000001000000001000000000001000000001000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 44, 45, 47, 48, 49, 51, 52, 54, 56, 57, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 44, 45, 47, 48, 49, 51, 52, 54, 56, 57, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 13697 (start 26) gridSmall61x60916 := runSmall61x60916

theorem grid : Lift.gate 61 20 26 frame split 61070
    (Carrier.stop 61 schedule gridSmall61x60916) = true := by decide +kernel

theorem entered : Lift.Entry rule 61070 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 61070 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=61070) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (61070+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=61070) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 61070 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x60916
