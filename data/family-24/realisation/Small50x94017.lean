import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall50x94017 50 0x5006007000000000000000001002000001002000001000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 42 "" 16384 19575
#last_grid gridSmall50x94017 runSmall50x94017

namespace Small50x94017
def rule := Lift.literal 49 [4, 10, 16, 22, 28, 34, 36, 39, 42, 43, 44, 45, 46]
def split : Second.Split 4 := ⟨1,2,1,0,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-32),.east⟩
def schedule := 0x5006007000000000000000001002000001002000001000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 50 schedule :=
  Lift.checked (k:=49) (rs:=[4, 10, 16, 22, 28, 34, 36, 39, 42, 43, 44, 45, 46]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=49) (rs:=[4, 10, 16, 22, 28, 34, 36, 39, 42, 43, 44, 45, 46]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 50 schedule 19575 (start 42) gridSmall50x94017 := runSmall50x94017

theorem grid : Lift.gate 50 15 42 frame split 95392
    (Carrier.stop 50 schedule gridSmall50x94017) = true := by decide +kernel

theorem entered : Lift.Entry rule 95392 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 95392 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=95392) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (95392+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=95392) entered prefix_agrees

#print axioms entered
#print axioms traversal
#print axioms least
end Small50x94017
