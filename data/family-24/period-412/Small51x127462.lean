import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall51x127462 51 0x1000000000000001002000001002000001000001000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 34 "" 16384 30248
#last_grid gridSmall51x127462 runSmall51x127462

namespace Small51x127462
def rule := Lift.literal 50 [4, 10, 16, 22, 28, 33, 34, 35, 37, 39, 42, 45, 46, 47, 48, 50]
def split : Second.Split 4 := ⟨0,2,2,1,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(44,25),.north⟩
def schedule := 0x1000000000000001002000001002000001000001000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 51 schedule :=
  Lift.checked (k:=50) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 37, 39, 42, 45, 46, 47, 48, 50]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=50) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 37, 39, 42, 45, 46, 47, 48, 50]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 51 schedule 30248 (start 34) gridSmall51x127462 := runSmall51x127462

theorem grid : Lift.gate 51 33 34 frame split 127767
    (Carrier.stop 51 schedule gridSmall51x127462) = true := by decide +kernel

theorem entered : Lift.Entry rule 127767 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 127767 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=127767) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (127767+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=127767) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 127767 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small51x127462
