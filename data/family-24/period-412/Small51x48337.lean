import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall51x48337 51 0x5000001000000001002003000000001000000000000000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 22 "" 16384 10796
#last_grid gridSmall51x48337 runSmall51x48337

namespace Small51x48337
def rule := Lift.literal 50 [4, 10, 16, 22, 28, 34, 35, 36, 37, 38, 39, 41, 42, 46, 47, 49]
def split : Second.Split 4 := ⟨1,2,3,0,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-16),.south⟩
def schedule := 0x5000001000000001002003000000001000000000000000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 51 schedule :=
  Lift.checked (k:=50) (rs:=[4, 10, 16, 22, 28, 34, 35, 36, 37, 38, 39, 41, 42, 46, 47, 49]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=50) (rs:=[4, 10, 16, 22, 28, 34, 35, 36, 37, 38, 39, 41, 42, 46, 47, 49]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 51 schedule 10796 (start 22) gridSmall51x48337 := runSmall51x48337

theorem grid : Lift.gate 51 24 22 frame split 48701
    (Carrier.stop 51 schedule gridSmall51x48337) = true := by decide +kernel

theorem entered : Lift.Entry rule 48701 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 48701 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=48701) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (48701+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=48701) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 48701 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small51x48337
