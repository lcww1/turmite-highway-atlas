import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x456741 54 0x1002003004000001000001000001002000001000001000000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 58 "" 16384 104796
#last_grid gridSmall54x456741 runSmall54x456741

namespace Small54x456741
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 35, 36, 37, 39, 41, 44, 46, 48, 53]
def split : Second.Split 4 := ⟨0,0,1,1,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(54,39),.north⟩
def schedule := 0x1002003004000001000001000001002000001000001000000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 35, 36, 37, 39, 41, 44, 46, 48, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 35, 36, 37, 39, 41, 44, 46, 48, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 104796 (start 58) gridSmall54x456741 := runSmall54x456741

theorem grid : Lift.gate 54 29 58 frame split 457067
    (Carrier.stop 54 schedule gridSmall54x456741) = true := by decide +kernel

theorem entered : Lift.Entry rule 457067 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 457067 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=457067) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (457067+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=457067) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 457067 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x456741
