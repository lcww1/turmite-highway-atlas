import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x53313 54 0x1002003004005000000001000000000001002000001000000000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 40 "" 16384 11401
#last_grid gridSmall54x53313 runSmall54x53313

namespace Small54x53313
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 34, 35, 36, 37, 39, 42, 43, 44, 46, 47, 53]
def split : Second.Split 4 := ⟨0,2,0,1,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-31,1),.west⟩
def schedule := 0x1002003004005000000001000000000001002000001000000000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 34, 35, 36, 37, 39, 42, 43, 44, 46, 47, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 34, 35, 36, 37, 39, 42, 43, 44, 46, 47, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 11401 (start 40) gridSmall54x53313 := runSmall54x53313

theorem grid : Lift.gate 54 38 40 frame split 53618
    (Carrier.stop 54 schedule gridSmall54x53313) = true := by decide +kernel

theorem entered : Lift.Entry rule 53618 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 53618 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=53618) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (53618+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=53618) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 53618 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x53313
