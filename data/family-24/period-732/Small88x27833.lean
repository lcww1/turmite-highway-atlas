import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x27833 88 0x9000001000000000000000000001000000001000001000000001000000001002000001000000000000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 19 "" 16384 3641
#last_grid gridSmall88x27833 runSmall88x27833

namespace Small88x27833
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 60, 61, 62, 63, 65, 68, 69, 71, 72, 74, 76, 77, 79, 80, 81, 82, 83, 84, 86]
def split : Second.Split 8 := ⟨0,6,8,5,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x9000001000000000000000000001000000001000001000000001000000001002000001000000000000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 60, 61, 62, 63, 65, 68, 69, 71, 72, 74, 76, 77, 79, 80, 81, 82, 83, 84, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 60, 61, 62, 63, 65, 68, 69, 71, 72, 74, 76, 77, 79, 80, 81, 82, 83, 84, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3641 (start 19) gridSmall88x27833 := runSmall88x27833

theorem grid : Lift.gate 88 13 19 frame split 28383
    (Carrier.stop 88 schedule gridSmall88x27833) = true := by decide +kernel

theorem entered : Lift.Entry rule 28383 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 28383 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=28383) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (28383+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=28383) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 28383 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x27833
