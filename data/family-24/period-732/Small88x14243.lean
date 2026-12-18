import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x14243 88 0x9000000001000000001002003000001002000000001000001002003004005000001002003004000001002000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 1370
#last_grid gridSmall88x14243 runSmall88x14243

namespace Small88x14243
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 61, 66, 72, 74, 75, 78, 82, 83, 85, 86]
def split : Second.Split 8 := ⟨4,1,1,1,5,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-5),.east⟩
def schedule := 0x9000000001000000001002003000001002000000001000001002003004005000001002003004000001002000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 61, 66, 72, 74, 75, 78, 82, 83, 85, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 61, 66, 72, 74, 75, 78, 82, 83, 85, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 1370 (start 11) gridSmall88x14243 := runSmall88x14243

theorem grid : Lift.gate 88 20 11 frame split 14454
    (Carrier.stop 88 schedule gridSmall88x14243) = true := by decide +kernel

theorem entered : Lift.Entry rule 14454 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 14454 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=14454) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (14454+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=14454) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 14454 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x14243
