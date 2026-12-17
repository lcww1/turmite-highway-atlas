import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x23200 55 0x5000000000001000000000001000001002000000001000001000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 26 "" 16384 4404
#last_grid gridSmall55x23200 runSmall55x23200

namespace Small55x23200
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 35, 37, 39, 41, 42, 45, 47, 48, 49, 51, 52, 53]
def split : Second.Split 4 := ⟨1,0,4,0,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-14),.south⟩
def schedule := 0x5000000000001000000000001000001002000000001000001000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 39, 41, 42, 45, 47, 48, 49, 51, 52, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 39, 41, 42, 45, 47, 48, 49, 51, 52, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 4404 (start 26) gridSmall55x23200 := runSmall55x23200

theorem grid : Lift.gate 55 13 26 frame split 23713
    (Carrier.stop 55 schedule gridSmall55x23200) = true := by decide +kernel

theorem entered : Lift.Entry rule 23713 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 23713 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=23713) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (23713+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=23713) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 23713 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x23200
