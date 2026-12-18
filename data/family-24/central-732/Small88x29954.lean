import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x29954 88 0x1002000000001002003004005006000001002000001000001002000001002003004005000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 12 "" 16384 3645
#last_grid gridSmall88x29954 runSmall88x29954

namespace Small88x29954
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 83, 84, 87]
def split : Second.Split 8 := ⟨0,4,3,5,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1002000000001002003004005006000001002000001000001002000001002003004005000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 83, 84, 87]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 83, 84, 87]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3645 (start 12) gridSmall88x29954 := runSmall88x29954

theorem grid : Lift.gate 88 13 12 frame split 30591
    (Carrier.stop 88 schedule gridSmall88x29954) = true := by decide +kernel

theorem entered : Lift.Entry rule 30591 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 30591 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=30591) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (30591+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=30591) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 30591 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x29954
