import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x43119 88 0x900a00b00c00d00e00000000000000100200000100200300400500600700000000100000000100200000000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 27 "" 16384 4409
#last_grid gridSmall88x43119 runSmall88x43119

namespace Small88x43119
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 59, 60, 63, 64, 66, 67, 75, 78, 79, 80, 81]
def split : Second.Split 8 := ⟨1,3,3,4,3,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,25),.west⟩
def schedule := 0x900a00b00c00d00e00000000000000100200000100200300400500600700000000100000000100200000000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 60, 63, 64, 66, 67, 75, 78, 79, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 60, 63, 64, 66, 67, 75, 78, 79, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 4409 (start 27) gridSmall88x43119 := runSmall88x43119

theorem grid : Lift.gate 88 15 27 frame split 43802
    (Carrier.stop 88 schedule gridSmall88x43119) = true := by decide +kernel

theorem entered : Lift.Entry rule 43802 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 43802 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=43802) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (43802+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=43802) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 43802 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x43119
