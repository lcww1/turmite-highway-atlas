import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x38947 88 0x1002000000001002003000000001000001002003000001002003000000001002003000000001000001000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 28 "" 16384 4680
#last_grid gridSmall88x38947 runSmall88x38947

namespace Small88x38947
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 58, 60, 62, 63, 67, 68, 72, 76, 78, 79, 83, 84, 87]
def split : Second.Split 8 := ⟨5,0,4,0,6,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,13),.north⟩
def schedule := 0x1002000000001002003000000001000001002003000001002003000000001002003000000001000001000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 60, 62, 63, 67, 68, 72, 76, 78, 79, 83, 84, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 60, 62, 63, 67, 68, 72, 76, 78, 79, 83, 84, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 4680 (start 28) gridSmall88x38947 := runSmall88x38947

theorem grid : Lift.gate 88 16 28 frame split 39847
    (Carrier.stop 88 schedule gridSmall88x38947) = true := by decide +kernel

theorem entered : Lift.Entry rule 39847 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 39847 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=39847) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (39847+i)) 732 (2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=39847) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 39847 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x38947
