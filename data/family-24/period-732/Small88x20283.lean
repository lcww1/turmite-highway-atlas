import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x20283 88 0x900000000100000000100200000000100000100000000000100200000100200000100200300400000000000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 30 "" 16384 2141
#last_grid gridSmall88x20283 runSmall88x20283

namespace Small88x20283
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 59, 60, 61, 66, 69, 72, 73, 74, 76, 78, 79, 82, 83, 85, 86]
def split : Second.Split 8 := ⟨4,2,8,1,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,5),.south⟩
def schedule := 0x900000000100000000100200000000100000100000000000100200000100200000100200300400000000000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 60, 61, 66, 69, 72, 73, 74, 76, 78, 79, 82, 83, 85, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 60, 61, 66, 69, 72, 73, 74, 76, 78, 79, 82, 83, 85, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2141 (start 30) gridSmall88x20283 := runSmall88x20283

theorem grid : Lift.gate 88 24 30 frame split 20511
    (Carrier.stop 88 schedule gridSmall88x20283) = true := by decide +kernel

theorem entered : Lift.Entry rule 20511 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 20511 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=20511) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (20511+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=20511) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 20511 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x20283
