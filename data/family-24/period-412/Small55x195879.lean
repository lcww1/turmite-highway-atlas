import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x195879 55 0x5000000000000000000001002003000000000001000000000001002000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 44 "" 16384 55201
#last_grid gridSmall55x195879 runSmall55x195879

namespace Small55x195879
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 34, 35, 38, 39, 40, 42, 43, 44, 48, 49, 50, 51, 52, 53]
def split : Second.Split 4 := ⟨1,0,0,0,2,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-39,1),.west⟩
def schedule := 0x5000000000000000000001002003000000000001000000000001002000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 38, 39, 40, 42, 43, 44, 48, 49, 50, 51, 52, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 38, 39, 40, 42, 43, 44, 48, 49, 50, 51, 52, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 55201 (start 44) gridSmall55x195879 := runSmall55x195879

theorem grid : Lift.gate 55 51 44 frame split 196418
    (Carrier.stop 55 schedule gridSmall55x195879) = true := by decide +kernel

theorem entered : Lift.Entry rule 196418 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 196418 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=196418) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (196418+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=196418) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 196418 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x195879
