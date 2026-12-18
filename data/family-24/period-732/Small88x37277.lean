import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x37277 88 0x100200300000100200300000000000000000000100200000000100200000100200300000000100200000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 21 "" 16384 4722
#last_grid gridSmall88x37277 runSmall88x37277

namespace Small88x37277
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 59, 62, 63, 67, 70, 71, 74, 75, 76, 77, 78, 79, 83, 87]
def split : Second.Split 8 := ⟨0,6,6,5,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,24),.west⟩
def schedule := 0x100200300000100200300000000000000000000100200000000100200000100200300000000100200000100200300400500600700800900a000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 62, 63, 67, 70, 71, 74, 75, 76, 77, 78, 79, 83, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 59, 62, 63, 67, 70, 71, 74, 75, 76, 77, 78, 79, 83, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 4722 (start 21) gridSmall88x37277 := runSmall88x37277

theorem grid : Lift.gate 88 15 21 frame split 37820
    (Carrier.stop 88 schedule gridSmall88x37277) = true := by decide +kernel

theorem entered : Lift.Entry rule 37820 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 37820 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=37820) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (37820+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=37820) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 37820 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x37277
