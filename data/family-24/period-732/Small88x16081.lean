import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x16081 88 0x900a000000001002000001002000001000000000000000001000000000000001002003000000000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 13 "" 16384 2262
#last_grid gridSmall88x16081 runSmall88x16081

namespace Small88x16081
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 63, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 81, 84, 85]
def split : Second.Split 8 := ⟨5,1,1,0,5,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,10),.west⟩
def schedule := 0x900a000000001002000001002000001000000000000000001000000000000001002003000000000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 63, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 81, 84, 85]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 62, 63, 67, 68, 69, 70, 72, 73, 74, 75, 76, 78, 81, 84, 85]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2262 (start 13) gridSmall88x16081 := runSmall88x16081

theorem grid : Lift.gate 88 15 13 frame split 16372
    (Carrier.stop 88 schedule gridSmall88x16081) = true := by decide +kernel

theorem entered : Lift.Entry rule 16372 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 16372 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=16372) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (16372+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=16372) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 16372 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x16081
