import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall125x32958 125 0x1002000001002000001002000000000001000000000000000001002000000000001002003004000001002003004005006007008000001002000001002000000001002003000001002000001000001002000001002003004005000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 15 "" 16384 4441
#last_grid gridSmall125x32958 runSmall125x32958

namespace Small125x32958
def rule := Lift.literal 124 [8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 101, 102, 103, 106, 107, 108, 109, 110, 112, 113, 114, 117, 120, 123, 124]
def split : Second.Split 8 := ⟨4,1,3,1,5,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0x1002000001002000001002000000000001000000000000000001002000000000001002003004000001002003004005006007008000001002000001002000000001002003000001002000001000001002000001002003004005000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 125 schedule :=
  Lift.checked (k:=124) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 101, 102, 103, 106, 107, 108, 109, 110, 112, 113, 114, 117, 120, 123, 124]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=124) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 101, 102, 103, 106, 107, 108, 109, 110, 112, 113, 114, 117, 120, 123, 124]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 125 schedule 4441 (start 15) gridSmall125x32958 := runSmall125x32958

theorem grid : Lift.gate 125 13 15 frame split 33511
    (Carrier.stop 125 schedule gridSmall125x32958) = true := by decide +kernel

theorem entered : Lift.Entry rule 33511 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 33511 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=33511) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (33511+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=33511) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 33511 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small125x32958
