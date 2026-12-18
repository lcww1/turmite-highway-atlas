import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x21056 88 0x1002003000000001000001000000001002003004005000000001002000001000001000000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 19 "" 16384 2553
#last_grid gridSmall88x21056 runSmall88x21056

namespace Small88x21056
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 63, 65, 67, 70, 71, 77, 78, 80, 82, 83, 87]
def split : Second.Split 8 := ⟨4,6,0,1,0,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,15),.west⟩
def schedule := 0x1002003000000001000001000000001002003004005000000001002000001000001000000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 63, 65, 67, 70, 71, 77, 78, 80, 82, 83, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 63, 65, 67, 70, 71, 77, 78, 80, 82, 83, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2553 (start 19) gridSmall88x21056 := runSmall88x21056

theorem grid : Lift.gate 88 15 19 frame split 21602
    (Carrier.stop 88 schedule gridSmall88x21056) = true := by decide +kernel

theorem entered : Lift.Entry rule 21602 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 21602 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=21602) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (21602+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=21602) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 21602 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x21056
