import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x120148 54 0x5006007000000000001000001000000001000001000000001000001000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 37 "" 16384 29257
#last_grid gridSmall54x120148 runSmall54x120148

namespace Small54x120148
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 33, 34, 36, 38, 39, 41, 43, 44, 46, 48, 49, 50]
def split : Second.Split 4 := ⟨0,2,0,1,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(3,34),.north⟩
def schedule := 0x5006007000000000001000001000000001000001000000001000001000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 33, 34, 36, 38, 39, 41, 43, 44, 46, 48, 49, 50]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 33, 34, 36, 38, 39, 41, 43, 44, 46, 48, 49, 50]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 29257 (start 37) gridSmall54x120148 := runSmall54x120148

theorem grid : Lift.gate 54 13 37 frame split 120497
    (Carrier.stop 54 schedule gridSmall54x120148) = true := by decide +kernel

theorem entered : Lift.Entry rule 120497 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 120497 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=120497) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (120497+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=120497) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 120497 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x120148
