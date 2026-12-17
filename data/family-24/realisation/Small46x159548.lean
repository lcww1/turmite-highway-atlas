import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall46x159548 46 0x1000000000000001002000001002003000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 39 "" 16384 33603
#last_grid gridSmall46x159548 runSmall46x159548

namespace Small46x159548
def rule := Lift.literal 45 [4, 10, 16, 22, 28, 33, 37, 40, 41, 42, 43, 45]
def split : Second.Split 4 := ⟨0,0,4,1,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,-25),.south⟩
def schedule := 0x1000000000000001002000001002003000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 46 schedule :=
  Lift.checked (k:=45) (rs:=[4, 10, 16, 22, 28, 33, 37, 40, 41, 42, 43, 45]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=45) (rs:=[4, 10, 16, 22, 28, 33, 37, 40, 41, 42, 43, 45]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 46 schedule 33603 (start 39) gridSmall46x159548 := runSmall46x159548

theorem grid : Lift.gate 46 13 39 frame split 160879
    (Carrier.stop 46 schedule gridSmall46x159548) = true := by decide +kernel

theorem entered : Lift.Entry rule 160879 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 160879 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=160879) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (160879+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=160879) entered prefix_agrees

#print axioms entered
#print axioms traversal
#print axioms least
end Small46x159548
