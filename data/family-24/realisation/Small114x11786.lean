import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall114x11786 114 0x400500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e000001002003004000001002003004005006000000000001002003004000001000000001002000001002003004005000001002003004000001002003004000001002003004000001002003004000001002003 20 "" 16384 2577
#last_grid gridSmall114x11786 runSmall114x11786

namespace Small114x11786
def rule := Lift.literal 113 [3, 8, 13, 18, 23, 29, 32, 33, 35, 40, 41, 42, 49, 54]
def split : Second.Split 3 := ⟨0,1,3,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-21),.south⟩
def schedule := 0x400500600700800900a00b00c00d00e00f01001101201301401501601701801901a01b01c01d01e01f02002102202302402502602702802902a02b02c02d02e02f03003103203303403503603703803903a03b03c03d03e000001002003004000001002003004005006000000000001002003004000001000000001002000001002003004005000001002003004000001002003004000001002003004000001002003004000001002003

theorem valid : Carrier.Law rule 114 schedule :=
  Lift.checked (k:=113) (rs:=[3, 8, 13, 18, 23, 29, 32, 33, 35, 40, 41, 42, 49, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 3 rule :=
  Lift.compatible (k:=113) (rs:=[3, 8, 13, 18, 23, 29, 32, 33, 35, 40, 41, 42, 49, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 114 schedule 2577 (start 20) gridSmall114x11786 := runSmall114x11786

theorem grid : Lift.gate 114 13 20 frame split 12903
    (Carrier.stop 114 schedule gridSmall114x11786) = true := by decide +kernel

theorem entered : Lift.Entry rule 12903 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 12903 (Lift.period 3) = turns split :=
  Lift.order (m:=3) (d:=split) (F:=frame) (w:=rule) (T:=12903) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (12903+i)) 332 (-2,-2) :=
  Lift.carried (m:=3) (d:=split) (F:=frame) (w:=rule) (T:=12903) entered prefix_agrees

#print axioms entered
#print axioms traversal
#print axioms least
end Small114x11786
