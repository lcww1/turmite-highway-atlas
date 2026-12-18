import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall133x30556 133 0x900a00b000001000001000000000001002003004000001000000001002003004005000000000000001002003004005006007008009000001002003004005006007008000001002000001002000000001002003000001002000001000001002000001002003004005000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 23 "" 16384 4312
#last_grid gridSmall133x30556 runSmall133x30556

namespace Small133x30556
def rule := Lift.literal 132 [8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 106, 107, 108, 109, 115, 116, 118, 123, 124, 125, 127, 129]
def split : Second.Split 8 := ⟨4,4,5,1,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x900a00b000001000001000000000001002003004000001000000001002003004005000000000000001002003004005006007008009000001002003004005006007008000001002000001002000000001002003000001002000001000001002000001002003004005000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 133 schedule :=
  Lift.checked (k:=132) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 106, 107, 108, 109, 115, 116, 118, 123, 124, 125, 127, 129]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=132) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 106, 107, 108, 109, 115, 116, 118, 123, 124, 125, 127, 129]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 133 schedule 4312 (start 23) gridSmall133x30556 := runSmall133x30556

theorem grid : Lift.gate 133 13 23 frame split 31089
    (Carrier.stop 133 schedule gridSmall133x30556) = true := by decide +kernel

theorem entered : Lift.Entry rule 31089 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 31089 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=31089) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (31089+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=31089) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 31089 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small133x30556
