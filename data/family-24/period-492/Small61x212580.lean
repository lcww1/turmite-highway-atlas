import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x212580 61 0x1000001002003000001002000001000001000000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 45 "" 16384 49271
#last_grid gridSmall61x212580 runSmall61x212580

namespace Small61x212580
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 45, 47, 50, 54, 56, 57, 58, 59, 60]
def split : Second.Split 5 := ⟨1,3,3,1,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(39,14),.north⟩
def schedule := 0x1000001002003000001002000001000001000000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 45, 47, 50, 54, 56, 57, 58, 59, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 45, 47, 50, 54, 56, 57, 58, 59, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 49271 (start 45) gridSmall61x212580 := runSmall61x212580

theorem grid : Lift.gate 61 29 45 frame split 212937
    (Carrier.stop 61 schedule gridSmall61x212580) = true := by decide +kernel

theorem entered : Lift.Entry rule 212937 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 212937 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=212937) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (212937+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=212937) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 212937 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x212580
