import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall127x21006 127 0x1002000001000000000000000000000000001002003000001002003000001002003000001002003004000001002003004005006007008000001000001002003000001002000000001000001002000000000000000001000001000001000000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 15 "" 16384 3299
#last_grid gridSmall127x21006 runSmall127x21006

namespace Small127x21006
def rule := Lift.literal 126 [8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 64, 66, 68, 69, 70, 71, 72, 75, 77, 78, 81, 85, 87, 96, 101, 105, 109, 113, 114, 115, 116, 117, 118, 119, 120, 122, 125, 126]
def split : Second.Split 8 := ⟨4,2,3,1,4,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1002000001000000000000000000000000001002003000001002003000001002003000001002003004000001002003004005006007008000001000001002003000001002000000001000001002000000000000000001000001000001000000001000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 127 schedule :=
  Lift.checked (k:=126) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 64, 66, 68, 69, 70, 71, 72, 75, 77, 78, 81, 85, 87, 96, 101, 105, 109, 113, 114, 115, 116, 117, 118, 119, 120, 122, 125, 126]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=126) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 61, 62, 64, 66, 68, 69, 70, 71, 72, 75, 77, 78, 81, 85, 87, 96, 101, 105, 109, 113, 114, 115, 116, 117, 118, 119, 120, 122, 125, 126]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 127 schedule 3299 (start 15) gridSmall127x21006 := runSmall127x21006

theorem grid : Lift.gate 127 13 15 frame split 21551
    (Carrier.stop 127 schedule gridSmall127x21006) = true := by decide +kernel

theorem entered : Lift.Entry rule 21551 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 21551 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=21551) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (21551+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=21551) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 21551 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small127x21006
