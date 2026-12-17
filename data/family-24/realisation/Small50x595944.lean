import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall50x595944 50 0x5000000001002000000000001000000001002003000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 61 "" 16384 133759
#last_grid gridSmall50x595944 runSmall50x595944

namespace Small50x595944
def rule := Lift.literal 49 [4, 10, 16, 22, 28, 35, 39, 40, 42, 43, 44, 47, 48]
def split : Second.Split 4 := ⟨0,2,1,1,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(61,-14),.north⟩
def schedule := 0x5000000001002000000000001000000001002003000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 50 schedule :=
  Lift.checked (k:=49) (rs:=[4, 10, 16, 22, 28, 35, 39, 40, 42, 43, 44, 47, 48]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=49) (rs:=[4, 10, 16, 22, 28, 35, 39, 40, 42, 43, 44, 47, 48]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 50 schedule 133759 (start 61) gridSmall50x595944 := runSmall50x595944

theorem grid : Lift.gate 50 110 61 frame split 597289
    (Carrier.stop 50 schedule gridSmall50x595944) = true := by decide +kernel

theorem entered : Lift.Entry rule 597289 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 597289 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=597289) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (597289+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=597289) entered prefix_agrees

#print axioms entered
#print axioms traversal
#print axioms least
end Small50x595944
