import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall50x16552 50 0x1000001002003004005006007008000001002000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 21 "" 16384 2880
#last_grid gridSmall50x16552 runSmall50x16552

namespace Small50x16552
def rule := Lift.literal 49 [4, 10, 16, 22, 28, 34, 35, 38, 47, 49]
def split : Second.Split 4 := ⟨0,1,4,1,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,11),.north⟩
def schedule := 0x1000001002003004005006007008000001002000000001002003004005000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 50 schedule :=
  Lift.checked (k:=49) (rs:=[4, 10, 16, 22, 28, 34, 35, 38, 47, 49]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=49) (rs:=[4, 10, 16, 22, 28, 34, 35, 38, 47, 49]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 50 schedule 2880 (start 21) gridSmall50x16552 := runSmall50x16552

theorem grid : Lift.gate 50 18 21 frame split 17919
    (Carrier.stop 50 schedule gridSmall50x16552) = true := by decide +kernel

theorem entered : Lift.Entry rule 17919 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 17919 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=17919) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (17919+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=17919) entered prefix_agrees

#print axioms entered
#print axioms traversal
#print axioms least
end Small50x16552
