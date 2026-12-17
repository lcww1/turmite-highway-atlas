import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall43x859944 43 0x1000001002003004000001002003004000000000001002003004000001002003004000001002003004000001002003004000001002003004000001002003 94 "" 16384 205587
#last_grid gridSmall43x859944 runSmall43x859944

namespace Small43x859944
def rule := Lift.literal 42 [3, 8, 13, 18, 23, 28, 29, 30, 35, 40, 42]
def split : Second.Split 3 := ⟨0,1,3,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(30,-85),.south⟩
def schedule := 0x1000001002003004000001002003004000000000001002003004000001002003004000001002003004000001002003004000001002003004000001002003

theorem valid : Carrier.Law rule 43 schedule :=
  Lift.checked (k:=42) (rs:=[3, 8, 13, 18, 23, 28, 29, 30, 35, 40, 42]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 3 rule :=
  Lift.compatible (k:=42) (rs:=[3, 8, 13, 18, 23, 28, 29, 30, 35, 40, 42]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 43 schedule 205587 (start 94) gridSmall43x859944 := runSmall43x859944

theorem grid : Lift.gate 43 13 94 frame split 860187
    (Carrier.stop 43 schedule gridSmall43x859944) = true := by decide +kernel

theorem entered : Lift.Entry rule 860187 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 860187 (Lift.period 3) = turns split :=
  Lift.order (m:=3) (d:=split) (F:=frame) (w:=rule) (T:=860187) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (860187+i)) 332 (-2,-2) :=
  Lift.carried (m:=3) (d:=split) (F:=frame) (w:=rule) (T:=860187) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 860187 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small43x859944
