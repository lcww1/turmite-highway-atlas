import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall51x13470 51 0x1002003000000000000000001002003004000000001002003004005006007000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 17 "" 16384 2522
#last_grid gridSmall51x13470 runSmall51x13470

namespace Small51x13470
def rule := Lift.literal 50 [4, 10, 16, 22, 28, 36, 37, 42, 43, 44, 45, 46, 50]
def split : Second.Split 4 := ⟨0,2,4,1,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,18),.west⟩
def schedule := 0x1002003000000000000000001002003004000000001002003004005006007000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 51 schedule :=
  Lift.checked (k:=50) (rs:=[4, 10, 16, 22, 28, 36, 37, 42, 43, 44, 45, 46, 50]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=50) (rs:=[4, 10, 16, 22, 28, 36, 37, 42, 43, 44, 45, 46, 50]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 51 schedule 2522 (start 17) gridSmall51x13470 := runSmall51x13470

theorem grid : Lift.gate 51 14 17 frame split 13592
    (Carrier.stop 51 schedule gridSmall51x13470) = true := by decide +kernel

theorem entered : Lift.Entry rule 13592 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 13592 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=13592) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (13592+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=13592) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 13592 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small51x13470
