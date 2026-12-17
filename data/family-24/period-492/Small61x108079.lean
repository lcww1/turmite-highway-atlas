import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x108079 61 0x1000000000000000000000001000000001000000001000001000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 34 "" 16384 27291
#last_grid gridSmall61x108079 runSmall61x108079

namespace Small61x108079
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 39, 40, 41, 42, 44, 46, 47, 49, 50, 52, 53, 54, 55, 56, 57, 58, 60]
def split : Second.Split 5 := ⟨2,3,1,0,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-36),.east⟩
def schedule := 0x1000000000000000000000001000000001000000001000001000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 44, 46, 47, 49, 50, 52, 53, 54, 55, 56, 57, 58, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 44, 46, 47, 49, 50, 52, 53, 54, 55, 56, 57, 58, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 27291 (start 34) gridSmall61x108079 := runSmall61x108079

theorem grid : Lift.gate 61 16 34 frame split 108432
    (Carrier.stop 61 schedule gridSmall61x108079) = true := by decide +kernel

theorem entered : Lift.Entry rule 108432 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 108432 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=108432) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (108432+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=108432) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 108432 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x108079
