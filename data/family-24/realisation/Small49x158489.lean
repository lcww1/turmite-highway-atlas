import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall49x158489 49 0x1002003000000001002000000001000000001000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 47 "" 16384 36708
#last_grid gridSmall49x158489 runSmall49x158489

namespace Small49x158489
def rule := Lift.literal 48 [4, 10, 16, 22, 28, 33, 34, 36, 37, 39, 40, 43, 44, 48]
def split : Second.Split 4 := ⟨1,1,4,0,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,44),.west⟩
def schedule := 0x1002003000000001002000000001000000001000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 49 schedule :=
  Lift.checked (k:=48) (rs:=[4, 10, 16, 22, 28, 33, 34, 36, 37, 39, 40, 43, 44, 48]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=48) (rs:=[4, 10, 16, 22, 28, 33, 34, 36, 37, 39, 40, 43, 44, 48]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 49 schedule 36708 (start 47) gridSmall49x158489 := runSmall49x158489

theorem grid : Lift.gate 49 14 47 frame split 159852
    (Carrier.stop 49 schedule gridSmall49x158489) = true := by decide +kernel

theorem entered : Lift.Entry rule 159852 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 159852 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=159852) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (159852+i)) 412 (-2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=159852) entered prefix_agrees

#print axioms entered
#print axioms traversal
#print axioms least
end Small49x158489
