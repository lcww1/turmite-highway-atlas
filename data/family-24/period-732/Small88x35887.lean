import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x35887 88 0x1002003004005006007008000000001000000001002003000001000001000000001002003000001000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 21 "" 16384 4703
#last_grid gridSmall88x35887 runSmall88x35887

namespace Small88x35887
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 59, 63, 64, 66, 68, 72, 73, 75, 76, 85, 86, 87]
def split : Second.Split 8 := ⟨4,0,6,1,6,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,23),.west⟩
def schedule := 0x1002003004005006007008000000001000000001002003000001000001000000001002003000001000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 59, 63, 64, 66, 68, 72, 73, 75, 76, 85, 86, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 59, 63, 64, 66, 68, 72, 73, 75, 76, 85, 86, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 4703 (start 21) gridSmall88x35887 := runSmall88x35887

theorem grid : Lift.gate 88 15 21 frame split 36586
    (Carrier.stop 88 schedule gridSmall88x35887) = true := by decide +kernel

theorem entered : Lift.Entry rule 36586 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 36586 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=36586) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (36586+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=36586) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 36586 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x35887
