import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x22911 88 0x900a000000000001002000001000000001000000001000001000000001000001002003000000001002000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 17 "" 16384 2507
#last_grid gridSmall88x22911 runSmall88x22911

namespace Small88x22911
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 67, 69, 70, 72, 74, 75, 77, 78, 80, 83, 84, 85]
def split : Second.Split 8 := ⟨5,4,7,0,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-8),.east⟩
def schedule := 0x900a000000000001002000001000000001000000001000001000000001000001002003000000001002000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 67, 69, 70, 72, 74, 75, 77, 78, 80, 83, 84, 85]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 67, 69, 70, 72, 74, 75, 77, 78, 80, 83, 84, 85]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2507 (start 17) gridSmall88x22911 := runSmall88x22911

theorem grid : Lift.gate 88 17 17 frame split 23432
    (Carrier.stop 88 schedule gridSmall88x22911) = true := by decide +kernel

theorem entered : Lift.Entry rule 23432 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 23432 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=23432) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (23432+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=23432) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 23432 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x22911
