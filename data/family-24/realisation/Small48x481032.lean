import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall48x481032 48 0x1002003004000001002000000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 54 "" 16384 111453
#last_grid gridSmall48x481032 runSmall48x481032

namespace Small48x481032
def rule := Lift.literal 47 [4, 10, 16, 22, 28, 33, 35, 36, 39, 44, 45, 46, 47]
def split : Second.Split 4 := ⟨1,1,2,0,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-36,-31),.south⟩
def schedule := 0x1002003004000001002000000001000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 48 schedule :=
  Lift.checked (k:=47) (rs:=[4, 10, 16, 22, 28, 33, 35, 36, 39, 44, 45, 46, 47]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=47) (rs:=[4, 10, 16, 22, 28, 33, 35, 36, 39, 44, 45, 46, 47]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 48 schedule 111453 (start 54) gridSmall48x481032 := runSmall48x481032

theorem grid : Lift.gate 48 28 54 frame split 482411
    (Carrier.stop 48 schedule gridSmall48x481032) = true := by decide +kernel

theorem entered : Lift.Entry rule 482411 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 482411 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=482411) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (482411+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=482411) entered prefix_agrees

#print axioms entered
#print axioms traversal
#print axioms least
end Small48x481032
