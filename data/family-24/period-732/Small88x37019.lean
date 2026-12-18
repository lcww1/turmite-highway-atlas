import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x37019 88 0x1000001000001002000000001000000000001000001002000000000001000001000001000001002003000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 18 "" 16384 5213
#last_grid gridSmall88x37019 runSmall88x37019

namespace Small88x37019
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 61, 63, 65, 67, 68, 69, 72, 74, 75, 76, 78, 79, 82, 84, 86, 87]
def split : Second.Split 8 := ⟨5,0,8,0,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,17),.west⟩
def schedule := 0x1000001000001002000000001000000000001000001002000000000001000001000001000001002003000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 61, 63, 65, 67, 68, 69, 72, 74, 75, 76, 78, 79, 82, 84, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 61, 63, 65, 67, 68, 69, 72, 74, 75, 76, 78, 79, 82, 84, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 5213 (start 18) gridSmall88x37019 := runSmall88x37019

theorem grid : Lift.gate 88 20 18 frame split 37262
    (Carrier.stop 88 schedule gridSmall88x37019) = true := by decide +kernel

theorem entered : Lift.Entry rule 37262 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 37262 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=37262) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (37262+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=37262) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 37262 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x37019
