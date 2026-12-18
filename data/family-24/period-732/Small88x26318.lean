import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x26318 88 0x9000000001002000001000001000001000001000000001002003004000000000001000001000001000000001000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 16 "" 16384 3456
#last_grid gridSmall88x26318 runSmall88x26318

namespace Small88x26318
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 59, 60, 62, 64, 66, 67, 68, 73, 74, 76, 78, 80, 82, 85, 86]
def split : Second.Split 8 := ⟨1,5,0,4,1,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,18),.west⟩
def schedule := 0x9000000001002000001000001000001000001000000001002003004000000000001000001000001000000001000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 59, 60, 62, 64, 66, 67, 68, 73, 74, 76, 78, 80, 82, 85, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 59, 60, 62, 64, 66, 67, 68, 73, 74, 76, 78, 80, 82, 85, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3456 (start 16) gridSmall88x26318 := runSmall88x26318

theorem grid : Lift.gate 88 16 16 frame split 27264
    (Carrier.stop 88 schedule gridSmall88x26318) = true := by decide +kernel

theorem entered : Lift.Entry rule 27264 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 27264 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=27264) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (27264+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=27264) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 27264 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x26318
