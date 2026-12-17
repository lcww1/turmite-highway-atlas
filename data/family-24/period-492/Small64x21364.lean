import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x21364 64 0x6007008000000001000001000000001002000000000000001000000001000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 21 "" 16384 4228
#last_grid gridSmall64x21364 runSmall64x21364

namespace Small64x21364
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 42, 43, 45, 46, 48, 49, 50, 51, 54, 55, 57, 59, 60]
def split : Second.Split 5 := ⟨0,3,5,2,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-14),.south⟩
def schedule := 0x6007008000000001000001000000001002000000000000001000000001000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 45, 46, 48, 49, 50, 51, 54, 55, 57, 59, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 45, 46, 48, 49, 50, 51, 54, 55, 57, 59, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 4228 (start 21) gridSmall64x21364 := runSmall64x21364

theorem grid : Lift.gate 64 16 21 frame split 21785
    (Carrier.stop 64 schedule gridSmall64x21364) = true := by decide +kernel

theorem entered : Lift.Entry rule 21785 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 21785 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=21785) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (21785+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=21785) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 21785 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x21364
