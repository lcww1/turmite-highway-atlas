import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x100480 54 0x1002000000001002000001002000000000001000000001002000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 33 "" 16384 21838
#last_grid gridSmall54x100480 runSmall54x100480

namespace Small54x100480
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 35, 38, 39, 41, 42, 43, 46, 49, 50, 53]
def split : Second.Split 4 := ⟨1,2,0,0,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-25,-28),.south⟩
def schedule := 0x1002000000001002000001002000000000001000000001002000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 35, 38, 39, 41, 42, 43, 46, 49, 50, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 35, 38, 39, 41, 42, 43, 46, 49, 50, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 21838 (start 33) gridSmall54x100480 := runSmall54x100480

theorem grid : Lift.gate 54 13 33 frame split 101009
    (Carrier.stop 54 schedule gridSmall54x100480) = true := by decide +kernel

theorem entered : Lift.Entry rule 101009 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 101009 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=101009) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (101009+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=101009) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 101009 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x100480
