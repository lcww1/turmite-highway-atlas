import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x27176 88 0x1000000000000001002003004000000001002003000001002000001002003000000000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 16 "" 16384 3671
#last_grid gridSmall88x27176 runSmall88x27176

namespace Small88x27176
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 63, 67, 70, 74, 75, 80, 81, 82, 83, 85, 86, 87]
def split : Second.Split 8 := ⟨0,2,7,5,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,11),.west⟩
def schedule := 0x1000000000000001002003004000000001002003000001002000001002003000000000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 63, 67, 70, 74, 75, 80, 81, 82, 83, 85, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 63, 67, 70, 74, 75, 80, 81, 82, 83, 85, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3671 (start 16) gridSmall88x27176 := runSmall88x27176

theorem grid : Lift.gate 88 18 16 frame split 27426
    (Carrier.stop 88 schedule gridSmall88x27176) = true := by decide +kernel

theorem entered : Lift.Entry rule 27426 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 27426 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=27426) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (27426+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=27426) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 27426 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x27176
