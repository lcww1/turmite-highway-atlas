import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall50x272408 50 0x1002003004005006000001000000001002000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 61 "" 16384 56980
#last_grid gridSmall50x272408 runSmall50x272408

namespace Small50x272408
def rule := Lift.literal 49 [4, 10, 16, 22, 28, 33, 35, 38, 39, 41, 48, 49]
def split : Second.Split 4 := ⟨0,0,3,1,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(44,29),.north⟩
def schedule := 0x1002003004005006000001000000001002000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 50 schedule :=
  Lift.checked (k:=49) (rs:=[4, 10, 16, 22, 28, 33, 35, 38, 39, 41, 48, 49]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=49) (rs:=[4, 10, 16, 22, 28, 33, 35, 38, 39, 41, 48, 49]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 50 schedule 56980 (start 61) gridSmall50x272408 := runSmall50x272408

theorem grid : Lift.gate 50 29 61 frame split 273791
    (Carrier.stop 50 schedule gridSmall50x272408) = true := by decide +kernel

theorem entered : Lift.Entry rule 273791 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 273791 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=273791) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (273791+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=273791) entered prefix_agrees

#print axioms entered
#print axioms traversal
#print axioms least
end Small50x272408
