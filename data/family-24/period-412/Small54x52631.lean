import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x52631 54 0x1002003004005000000000000000000000001000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 30 "" 16384 13279
#last_grid gridSmall54x52631 runSmall54x52631

namespace Small54x52631
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 34, 36, 37, 38, 39, 40, 41, 42, 48, 49, 50, 51, 52, 53]
def split : Second.Split 4 := ⟨0,2,4,1,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,27),.west⟩
def schedule := 0x1002003004005000000000000000000000001000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 34, 36, 37, 38, 39, 40, 41, 42, 48, 49, 50, 51, 52, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 34, 36, 37, 38, 39, 40, 41, 42, 48, 49, 50, 51, 52, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 13279 (start 30) gridSmall54x52631 := runSmall54x52631

theorem grid : Lift.gate 54 14 30 frame split 53010
    (Carrier.stop 54 schedule gridSmall54x52631) = true := by decide +kernel

theorem entered : Lift.Entry rule 53010 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 53010 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=53010) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (53010+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=53010) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 53010 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x52631
