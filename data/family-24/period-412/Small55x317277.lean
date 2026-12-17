import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x317277 55 0x1002000000000001002000001000001002003000000000000000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 44 "" 16384 79375
#last_grid gridSmall55x317277 runSmall55x317277

namespace Small55x317277
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 35, 36, 37, 38, 39, 40, 44, 46, 49, 50, 51, 54]
def split : Second.Split 4 := ⟨0,2,4,1,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-39,37),.west⟩
def schedule := 0x1002000000000001002000001000001002003000000000000000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 35, 36, 37, 38, 39, 40, 44, 46, 49, 50, 51, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 35, 36, 37, 38, 39, 40, 44, 46, 49, 50, 51, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 79375 (start 44) gridSmall55x317277 := runSmall55x317277

theorem grid : Lift.gate 55 55 44 frame split 317594
    (Carrier.stop 55 schedule gridSmall55x317277) = true := by decide +kernel

theorem entered : Lift.Entry rule 317594 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 317594 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=317594) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (317594+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=317594) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 317594 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x317277
