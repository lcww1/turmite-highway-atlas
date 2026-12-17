import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall53x62141 53 0x1000000000001002003004005000001002003000000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 40 "" 16384 12712
#last_grid gridSmall53x62141 runSmall53x62141

namespace Small53x62141
def rule := Lift.literal 52 [4, 10, 16, 22, 28, 35, 36, 37, 41, 47, 48, 49, 51, 52]
def split : Second.Split 4 := ⟨1,2,0,0,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-33,-14),.south⟩
def schedule := 0x1000000000001002003004005000001002003000000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 53 schedule :=
  Lift.checked (k:=52) (rs:=[4, 10, 16, 22, 28, 35, 36, 37, 41, 47, 48, 49, 51, 52]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=52) (rs:=[4, 10, 16, 22, 28, 35, 36, 37, 41, 47, 48, 49, 51, 52]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 53 schedule 12712 (start 40) gridSmall53x62141 := runSmall53x62141

theorem grid : Lift.gate 53 22 40 frame split 62445
    (Carrier.stop 53 schedule gridSmall53x62141) = true := by decide +kernel

theorem entered : Lift.Entry rule 62445 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 62445 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=62445) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (62445+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=62445) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 62445 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small53x62141
