import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x39656 88 0x9000000001000000001000001000000000000001002000001002000000000001000000001002003004005006000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 30 "" 16384 5314
#last_grid gridSmall88x39656 runSmall88x39656

namespace Small88x39656
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 64, 65, 67, 68, 69, 72, 75, 76, 77, 78, 80, 82, 83, 85, 86]
def split : Second.Split 8 := ⟨0,4,5,5,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-23,-4),.south⟩
def schedule := 0x9000000001000000001000001000000000000001002000001002000000000001000000001002003004005006000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 64, 65, 67, 68, 69, 72, 75, 76, 77, 78, 80, 82, 83, 85, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 64, 65, 67, 68, 69, 72, 75, 76, 77, 78, 80, 82, 83, 85, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 5314 (start 30) gridSmall88x39656 := runSmall88x39656

theorem grid : Lift.gate 88 23 30 frame split 40293
    (Carrier.stop 88 schedule gridSmall88x39656) = true := by decide +kernel

theorem entered : Lift.Entry rule 40293 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 40293 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=40293) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (40293+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=40293) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 40293 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x39656
