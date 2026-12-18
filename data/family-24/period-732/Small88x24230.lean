import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x24230 88 0x900a000000001000000000000001002003000001002000000001002000001000001002000001002003000001000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 18 "" 16384 2743
#last_grid gridSmall88x24230 runSmall88x24230

namespace Small88x24230
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 59, 63, 66, 68, 71, 72, 75, 79, 80, 81, 82, 84, 85]
def split : Second.Split 8 := ⟨1,3,2,4,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0x900a000000001000000000000001002003000001002000000001002000001000001002000001002003000001000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 59, 63, 66, 68, 71, 72, 75, 79, 80, 81, 82, 84, 85]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 59, 63, 66, 68, 71, 72, 75, 79, 80, 81, 82, 84, 85]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2743 (start 18) gridSmall88x24230 := runSmall88x24230

theorem grid : Lift.gate 88 14 18 frame split 24795
    (Carrier.stop 88 schedule gridSmall88x24230) = true := by decide +kernel

theorem entered : Lift.Entry rule 24795 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 24795 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=24795) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (24795+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=24795) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 24795 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x24230
