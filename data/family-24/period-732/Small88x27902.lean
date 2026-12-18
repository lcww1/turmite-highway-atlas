import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x27902 88 0x1000001000001000001000000001002003004005006007000001002000000000001000000001000001000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 23 "" 16384 3278
#last_grid gridSmall88x27902 runSmall88x27902

namespace Small88x27902
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 58, 60, 62, 63, 65, 66, 67, 70, 78, 79, 81, 83, 85, 87]
def split : Second.Split 8 := ⟨0,5,8,5,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,17),.north⟩
def schedule := 0x1000001000001000001000000001002003004005006007000001002000000000001000000001000001000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 60, 62, 63, 65, 66, 67, 70, 78, 79, 81, 83, 85, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 60, 62, 63, 65, 66, 67, 70, 78, 79, 81, 83, 85, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3278 (start 23) gridSmall88x27902 := runSmall88x27902

theorem grid : Lift.gate 88 21 23 frame split 28455
    (Carrier.stop 88 schedule gridSmall88x27902) = true := by decide +kernel

theorem entered : Lift.Entry rule 28455 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 28455 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=28455) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (28455+i)) 732 (2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=28455) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 28455 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x27902
