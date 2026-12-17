import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x29921 61 0x6007000001002003000001002000001000000000001000000000000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 24 "" 16384 6106
#last_grid gridSmall61x29921 runSmall61x29921

namespace Small61x29921
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 51, 54, 58]
def split : Second.Split 5 := ⟨2,0,0,0,3,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,24),.west⟩
def schedule := 0x6007000001002003000001002000001000000000001000000000000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 51, 54, 58]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 51, 54, 58]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 6106 (start 24) gridSmall61x29921 := runSmall61x29921

theorem grid : Lift.gate 61 15 24 frame split 30384
    (Carrier.stop 61 schedule gridSmall61x29921) = true := by decide +kernel

theorem entered : Lift.Entry rule 30384 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 30384 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=30384) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (30384+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=30384) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 30384 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x29921
