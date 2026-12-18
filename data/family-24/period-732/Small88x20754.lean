import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x20754 88 0x900a000000000001002000000000000000001002000000001000001000001002003000001000000000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 15 "" 16384 2571
#last_grid gridSmall88x20754 runSmall88x20754

namespace Small88x20754
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 60, 61, 62, 64, 68, 70, 72, 73, 76, 77, 78, 79, 80, 83, 84, 85]
def split : Second.Split 8 := ⟨2,3,2,3,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0x900a000000000001002000000000000000001002000000001000001000001002003000001000000000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 60, 61, 62, 64, 68, 70, 72, 73, 76, 77, 78, 79, 80, 83, 84, 85]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 60, 61, 62, 64, 68, 70, 72, 73, 76, 77, 78, 79, 80, 83, 84, 85]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2571 (start 15) gridSmall88x20754 := runSmall88x20754

theorem grid : Lift.gate 88 13 15 frame split 21307
    (Carrier.stop 88 schedule gridSmall88x20754) = true := by decide +kernel

theorem entered : Lift.Entry rule 21307 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 21307 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=21307) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (21307+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=21307) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 21307 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x20754
