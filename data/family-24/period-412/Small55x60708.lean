import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x60708 55 0x1002003000001002000001000000001000000000000000000000001000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 32 "" 16384 14493
#last_grid gridSmall55x60708 runSmall55x60708

namespace Small55x60708
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 34, 36, 37, 38, 39, 40, 41, 42, 44, 45, 47, 50, 54]
def split : Second.Split 4 := ⟨1,2,2,0,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(2,-23),.south⟩
def schedule := 0x1002003000001002000001000000001000000000000000000000001000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 34, 36, 37, 38, 39, 40, 41, 42, 44, 45, 47, 50, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 34, 36, 37, 38, 39, 40, 41, 42, 44, 45, 47, 50, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 14493 (start 32) gridSmall55x60708 := runSmall55x60708

theorem grid : Lift.gate 55 13 32 frame split 61003
    (Carrier.stop 55 schedule gridSmall55x60708) = true := by decide +kernel

theorem entered : Lift.Entry rule 61003 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 61003 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=61003) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (61003+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=61003) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 61003 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x60708
