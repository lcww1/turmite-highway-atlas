import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x30545 88 0x9000001002003004005006007000001002000001002003004000001000000000000001002003004005006000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 23 "" 16384 3200
#last_grid gridSmall88x30545 runSmall88x30545

namespace Small88x30545
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 58, 65, 66, 67, 68, 70, 75, 78, 86]
def split : Second.Split 8 := ⟨1,1,7,4,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,2),.west⟩
def schedule := 0x9000001002003004005006007000001002000001002003004000001000000000000001002003004005006000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 65, 66, 67, 68, 70, 75, 78, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 65, 66, 67, 68, 70, 75, 78, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3200 (start 23) gridSmall88x30545 := runSmall88x30545

theorem grid : Lift.gate 88 25 23 frame split 31120
    (Carrier.stop 88 schedule gridSmall88x30545) = true := by decide +kernel

theorem entered : Lift.Entry rule 31120 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 31120 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=31120) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (31120+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=31120) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 31120 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x30545
