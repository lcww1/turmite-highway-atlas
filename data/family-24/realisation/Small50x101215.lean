import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall50x101215 50 0x1000001002003004000000001002003004005006007008000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 47 "" 16384 19762
#last_grid gridSmall50x101215 runSmall50x101215

namespace Small50x101215
def rule := Lift.literal 49 [4, 10, 16, 22, 28, 37, 38, 43, 45, 46, 47, 48, 49]
def split : Second.Split 4 := ⟨1,2,0,0,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(31,-45),.east⟩
def schedule := 0x1000001002003004000000001002003004005006007008000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 50 schedule :=
  Lift.checked (k:=49) (rs:=[4, 10, 16, 22, 28, 37, 38, 43, 45, 46, 47, 48, 49]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=49) (rs:=[4, 10, 16, 22, 28, 37, 38, 43, 45, 46, 47, 48, 49]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 50 schedule 19762 (start 47) gridSmall50x101215 := runSmall50x101215

theorem grid : Lift.gate 50 19 47 frame split 102582
    (Carrier.stop 50 schedule gridSmall50x101215) = true := by decide +kernel

theorem entered : Lift.Entry rule 102582 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 102582 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=102582) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (102582+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=102582) entered prefix_agrees

#print axioms entered
#print axioms traversal
#print axioms least
end Small50x101215
