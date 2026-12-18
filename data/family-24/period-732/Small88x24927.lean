import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x24927 88 0x100000100000100200300400000100200000100000000000000100000000000000100000000000100200300400500600700800900a00b00c000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 19 "" 16384 3074
#last_grid gridSmall88x24927 runSmall88x24927

namespace Small88x24927
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 61, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 75, 78, 83, 85, 87]
def split : Second.Split 8 := ⟨2,5,0,3,1,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-2),.west⟩
def schedule := 0x100000100000100200300400000100200000100000000000000100000000000000100000000000100200300400500600700800900a00b00c000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 61, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 75, 78, 83, 85, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 61, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 75, 78, 83, 85, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3074 (start 19) gridSmall88x24927 := runSmall88x24927

theorem grid : Lift.gate 88 33 19 frame split 25504
    (Carrier.stop 88 schedule gridSmall88x24927) = true := by decide +kernel

theorem entered : Lift.Entry rule 25504 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 25504 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=25504) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (25504+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=25504) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 25504 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x24927
