import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x80775 61 0x6000000001000001000001000000001002003004005000000000001000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 33 "" 16384 16276
#last_grid gridSmall61x80775 runSmall61x80775

namespace Small61x80775
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 39, 40, 41, 43, 44, 45, 51, 52, 54, 56, 58, 59]
def split : Second.Split 5 := ⟨0,3,4,2,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-28,-14),.west⟩
def schedule := 0x6000000001000001000001000000001002003004005000000000001000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 43, 44, 45, 51, 52, 54, 56, 58, 59]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 43, 44, 45, 51, 52, 54, 56, 58, 59]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 16276 (start 33) gridSmall61x80775 := runSmall61x80775

theorem grid : Lift.gate 61 61 33 frame split 81196
    (Carrier.stop 61 schedule gridSmall61x80775) = true := by decide +kernel

theorem entered : Lift.Entry rule 81196 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 81196 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=81196) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (81196+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=81196) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 81196 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x80775
