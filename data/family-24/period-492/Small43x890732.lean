import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall43x890732 43 0x4005000001000001002003000000000000000000000000001002003000001002003004000001002003004000001002003004000001002003004000001002003 80 "" 16384 282803
#last_grid gridSmall43x890732 runSmall43x890732

namespace Small43x890732
def rule := Lift.literal 42 [3, 8, 13, 18, 23, 27, 28, 29, 30, 31, 32, 33, 34, 38, 40]
def split : Second.Split 3 := ⟨0,1,0,0,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,68),.north⟩
def schedule := 0x4005000001000001002003000000000000000000000000001002003000001002003004000001002003004000001002003004000001002003004000001002003

theorem valid : Carrier.Law rule 43 schedule :=
  Lift.checked (k:=42) (rs:=[3, 8, 13, 18, 23, 27, 28, 29, 30, 31, 32, 33, 34, 38, 40]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 3 rule :=
  Lift.compatible (k:=42) (rs:=[3, 8, 13, 18, 23, 27, 28, 29, 30, 31, 32, 33, 34, 38, 40]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 43 schedule 282803 (start 80) gridSmall43x890732 := runSmall43x890732

theorem grid : Lift.gate 43 18 80 frame split 891013
    (Carrier.stop 43 schedule gridSmall43x890732) = true := by decide +kernel

theorem entered : Lift.Entry rule 891013 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 891013 (Lift.period 3) = turns split :=
  Lift.order (m:=3) (d:=split) (F:=frame) (w:=rule) (T:=891013) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (891013+i)) 332 (2,2) :=
  Lift.carried (m:=3) (d:=split) (F:=frame) (w:=rule) (T:=891013) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 891013 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small43x890732
