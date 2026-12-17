import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x525148 61 0x1002000000000000001000000001000000000000000001002003000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 65 "" 16384 131848
#last_grid gridSmall61x525148 runSmall61x525148

namespace Small61x525148
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 40, 41, 45, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 60]
def split : Second.Split 5 := ⟨1,0,3,1,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(50,-9),.north⟩
def schedule := 0x1002000000000000001000000001000000000000000001002003000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 40, 41, 45, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 40, 41, 45, 46, 47, 48, 49, 51, 52, 54, 55, 56, 57, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 131848 (start 65) gridSmall61x525148 := runSmall61x525148

theorem grid : Lift.gate 61 88 65 frame split 525603
    (Carrier.stop 61 schedule gridSmall61x525148) = true := by decide +kernel

theorem entered : Lift.Entry rule 525603 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 525603 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=525603) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (525603+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=525603) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 525603 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x525148
