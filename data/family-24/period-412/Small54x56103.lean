import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall54x56103 54 0x1000001000000001002003004005006007008000000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 28 "" 16384 10613
#last_grid gridSmall54x56103 runSmall54x56103

namespace Small54x56103
def rule := Lift.literal 53 [4, 10, 16, 22, 28, 33, 35, 37, 38, 47, 48, 50, 52, 53]
def split : Second.Split 4 := ⟨1,0,3,0,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-30),.east⟩
def schedule := 0x1000001000000001002003004005006007008000000001000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 54 schedule :=
  Lift.checked (k:=53) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 38, 47, 48, 50, 52, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=53) (rs:=[4, 10, 16, 22, 28, 33, 35, 37, 38, 47, 48, 50, 52, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 54 schedule 10613 (start 28) gridSmall54x56103 := runSmall54x56103

theorem grid : Lift.gate 54 41 28 frame split 56568
    (Carrier.stop 54 schedule gridSmall54x56103) = true := by decide +kernel

theorem entered : Lift.Entry rule 56568 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 56568 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=56568) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (56568+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=56568) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 56568 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small54x56103
