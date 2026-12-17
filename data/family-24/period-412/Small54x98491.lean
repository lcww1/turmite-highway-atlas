import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x98491 54 0x1000001002003004000000001000000000000000001000000000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 29 "" 16384 25288
#last_grid gridSmall54x98491 runSmall54x98491

namespace Small54x98491
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 45, 46, 51, 53]
def split : Second.Split 4 := ⟨0,0,0,1,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,54),.west⟩
def schedule := 0x1000001002003004000000001000000000000000001000000000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 45, 46, 51, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 45, 46, 51, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 25288 (start 29) gridSmall54x98491 := runSmall54x98491

theorem grid : Lift.gate 54 15 29 frame split 98812
    (Carrier.stop 54 schedule gridSmall54x98491) = true := by decide +kernel

theorem entered : Lift.Entry rule 98812 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 98812 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=98812) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (98812+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=98812) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 98812 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x98491
