import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall127x42060 127 0x1000001000001000001002003000001000001000001002003004000000000000000000001002003000000000001002003004005006007008000001002000001002000000001002003000001002000001000001002000001002003004005000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 17 "" 16384 5971
#last_grid gridSmall127x42060 runSmall127x42060

namespace Small127x42060
def rule := Lift.literal 126 [8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 97, 98, 102, 103, 104, 105, 106, 107, 112, 114, 116, 120, 122, 124, 126]
def split : Second.Split 8 := ⟨3,5,3,2,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1000001000001000001002003000001000001000001002003004000000000000000000001002003000000000001002003004005006007008000001002000001002000000001002003000001002000001000001002000001002003004005000000000001000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 127 schedule :=
  Lift.checked (k:=126) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 97, 98, 102, 103, 104, 105, 106, 107, 112, 114, 116, 120, 122, 124, 126]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=126) (rs:=[8, 18, 28, 38, 48, 57, 58, 60, 61, 62, 68, 71, 73, 76, 80, 81, 84, 87, 96, 97, 98, 102, 103, 104, 105, 106, 107, 112, 114, 116, 120, 122, 124, 126]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 127 schedule 5971 (start 17) gridSmall127x42060 := runSmall127x42060

theorem grid : Lift.gate 127 15 17 frame split 42255
    (Carrier.stop 127 schedule gridSmall127x42060) = true := by decide +kernel

theorem entered : Lift.Entry rule 42255 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 42255 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=42255) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (42255+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=42255) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 42255 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small127x42060
