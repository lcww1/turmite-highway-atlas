import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x35187 61 0x6007008009000000001002000000000001002003004000001002003004000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 25 "" 16384 5302
#last_grid gridSmall61x35187 runSmall61x35187

namespace Small61x35187
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 40, 45, 50, 51, 52, 55, 56]
def split : Second.Split 5 := ⟨1,3,5,1,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,31),.north⟩
def schedule := 0x6007008009000000001002000000000001002003004000001002003004000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 40, 45, 50, 51, 52, 55, 56]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 40, 45, 50, 51, 52, 55, 56]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 5302 (start 25) gridSmall61x35187 := runSmall61x35187

theorem grid : Lift.gate 61 13 25 frame split 35543
    (Carrier.stop 61 schedule gridSmall61x35187) = true := by decide +kernel

theorem entered : Lift.Entry rule 35543 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 35543 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=35543) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (35543+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=35543) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 35543 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x35187
