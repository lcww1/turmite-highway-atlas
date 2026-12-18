import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x57471 88 0x900000000000100200300400000100200000100200300400500600000000000000100200300400500000100200300400500600700800900a00b000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 26 "" 16384 6103
#last_grid gridSmall88x57471 runSmall88x57471

namespace Small88x57471
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 60, 66, 67, 68, 69, 76, 79, 84, 85, 86]
def split : Second.Split 8 := ⟨0,1,3,5,5,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,-26),.east⟩
def schedule := 0x900000000000100200300400000100200000100200300400500600000000000000100200300400500000100200300400500600700800900a00b000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 60, 66, 67, 68, 69, 76, 79, 84, 85, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 60, 66, 67, 68, 69, 76, 79, 84, 85, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 6103 (start 26) gridSmall88x57471 := runSmall88x57471

theorem grid : Lift.gate 88 15 26 frame split 58108
    (Carrier.stop 88 schedule gridSmall88x57471) = true := by decide +kernel

theorem entered : Lift.Entry rule 58108 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 58108 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=58108) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (58108+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=58108) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 58108 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x57471
