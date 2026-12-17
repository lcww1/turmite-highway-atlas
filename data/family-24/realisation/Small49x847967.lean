import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall49x847967 49 0x5000001000000001000000001002000000000000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 59 "" 16384 242731
#last_grid gridSmall49x847967 runSmall49x847967

namespace Small49x847967
def rule := Lift.literal 48 [4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 38, 41, 42, 44, 45, 47]
def split : Second.Split 4 := ⟨0,0,4,1,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(26,-86),.east⟩
def schedule := 0x5000001000000001000000001002000000000000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 49 schedule :=
  Lift.checked (k:=48) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 38, 41, 42, 44, 45, 47]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=48) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 38, 41, 42, 44, 45, 47]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 49 schedule 242731 (start 59) gridSmall49x847967 := runSmall49x847967

theorem grid : Lift.gate 49 14 59 frame split 849376
    (Carrier.stop 49 schedule gridSmall49x847967) = true := by decide +kernel

theorem entered : Lift.Entry rule 849376 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 849376 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=849376) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (849376+i)) 412 (2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=849376) entered prefix_agrees

#print axioms entered
#print axioms traversal
#print axioms least
end Small49x847967
