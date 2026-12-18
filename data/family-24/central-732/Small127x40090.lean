import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall127x40090 127 0x1002003004000000000000001002000000000000000001002003000001002003004005006007008009000001002003004005006007008000000000000001000000000001000000000001000001002003000001000000001002000000001000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 14 "" 16384 6415
#last_grid gridSmall127x40090 runSmall127x40090

namespace Small127x40090
def rule := Lift.literal 126 [8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 67, 68, 70, 74, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 96, 106, 110, 111, 112, 113, 114, 117, 118, 119, 120, 125, 126]
def split : Second.Split 8 := ⟨4,3,4,1,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1002003004000000000000001002000000000000000001002003000001002003004005006007008009000001002003004005006007008000000000000001000000000001000000000001000001002003000001000000001002000000001000000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 127 schedule :=
  Lift.checked (k:=126) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 67, 68, 70, 74, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 96, 106, 110, 111, 112, 113, 114, 117, 118, 119, 120, 125, 126]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=126) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 61, 63, 64, 67, 68, 70, 74, 76, 77, 78, 80, 81, 82, 84, 85, 86, 87, 96, 106, 110, 111, 112, 113, 114, 117, 118, 119, 120, 125, 126]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 127 schedule 6415 (start 14) gridSmall127x40090 := runSmall127x40090

theorem grid : Lift.gate 127 13 14 frame split 40627
    (Carrier.stop 127 schedule gridSmall127x40090) = true := by decide +kernel

theorem entered : Lift.Entry rule 40627 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 40627 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=40627) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (40627+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=40627) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 40627 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small127x40090
