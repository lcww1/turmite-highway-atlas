import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x17253 88 0x900a00b000000001000001000001000000001000001000001000000000001002003004005006007000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 21 "" 16384 1823
#last_grid gridSmall88x17253 runSmall88x17253

namespace Small88x17253
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 60, 68, 69, 70, 72, 74, 76, 77, 79, 81, 83, 84]
def split : Second.Split 8 := ⟨3,4,2,2,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0x900a00b000000001000001000001000000001000001000001000000000001002003004005006007000001002000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 60, 68, 69, 70, 72, 74, 76, 77, 79, 81, 83, 84]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 60, 68, 69, 70, 72, 74, 76, 77, 79, 81, 83, 84]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 1823 (start 21) gridSmall88x17253 := runSmall88x17253

theorem grid : Lift.gate 88 13 21 frame split 17795
    (Carrier.stop 88 schedule gridSmall88x17253) = true := by decide +kernel

theorem entered : Lift.Entry rule 17795 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 17795 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=17795) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (17795+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=17795) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 17795 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x17253
