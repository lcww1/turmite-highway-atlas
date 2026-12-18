import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x21174 88 0x9000001000001002000001000000001000001002000001000001002003004005000001000001002000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 17 "" 16384 2707
#last_grid gridSmall88x21174 runSmall88x21174

namespace Small88x21174
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 60, 63, 65, 71, 73, 76, 78, 79, 81, 84, 86]
def split : Second.Split 8 := ⟨0,3,7,5,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x9000001000001002000001000000001000001002000001000001002003004005000001000001002000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 63, 65, 71, 73, 76, 78, 79, 81, 84, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 63, 65, 71, 73, 76, 78, 79, 81, 84, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 2707 (start 17) gridSmall88x21174 := runSmall88x21174

theorem grid : Lift.gate 88 13 17 frame split 21747
    (Carrier.stop 88 schedule gridSmall88x21174) = true := by decide +kernel

theorem entered : Lift.Entry rule 21747 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 21747 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=21747) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (21747+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=21747) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 21747 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x21174
