import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x32423 88 0x9000001002000000001002003000001000001000000000000000000001002000000001000001002003000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 19 "" 16384 4846
#last_grid gridSmall88x32423 runSmall88x32423

namespace Small88x32423
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 63, 65, 66, 69, 70, 71, 72, 73, 74, 76, 78, 82, 83, 86]
def split : Second.Split 8 := ⟨0,3,8,5,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,14),.west⟩
def schedule := 0x9000001002000000001002003000001000001000000000000000000001002000000001000001002003000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 63, 65, 66, 69, 70, 71, 72, 73, 74, 76, 78, 82, 83, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 63, 65, 66, 69, 70, 71, 72, 73, 74, 76, 78, 82, 83, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 4846 (start 19) gridSmall88x32423 := runSmall88x32423

theorem grid : Lift.gate 88 14 19 frame split 33060
    (Carrier.stop 88 schedule gridSmall88x32423) = true := by decide +kernel

theorem entered : Lift.Entry rule 33060 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 33060 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=33060) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (33060+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=33060) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 33060 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x32423
