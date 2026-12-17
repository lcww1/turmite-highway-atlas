import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall49x984410 49 0x1002000001000000001000001002000000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 84 "" 16384 249223
#last_grid gridSmall49x984410 runSmall49x984410

namespace Small49x984410
def rule := Lift.literal 48 [4, 10, 16, 22, 28, 34, 35, 36, 39, 41, 42, 44, 47, 48]
def split : Second.Split 4 := ⟨1,2,1,0,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(107,-2),.north⟩
def schedule := 0x1002000001000000001000001002000000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 49 schedule :=
  Lift.checked (k:=48) (rs:=[4, 10, 16, 22, 28, 34, 35, 36, 39, 41, 42, 44, 47, 48]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=48) (rs:=[4, 10, 16, 22, 28, 34, 35, 36, 39, 41, 42, 44, 47, 48]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 49 schedule 249223 (start 84) gridSmall49x984410 := runSmall49x984410

theorem grid : Lift.gate 49 82 84 frame split 985785
    (Carrier.stop 49 schedule gridSmall49x984410) = true := by decide +kernel

theorem entered : Lift.Entry rule 985785 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 985785 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=985785) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (985785+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=985785) entered prefix_agrees

#print axioms entered
#print axioms traversal
#print axioms least
end Small49x984410
