import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x33039 88 0x900a00b00c00d00e00f000001000000001002000001002003004005006007000000001000000001002000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 23 "" 16384 3667
#last_grid gridSmall88x33039 runSmall88x33039

namespace Small88x33039
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 65, 66, 74, 77, 78, 80]
def split : Second.Split 8 := ⟨5,5,4,0,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-17),.south⟩
def schedule := 0x900a00b00c00d00e00f000001000000001002000001002003004005006007000000001000000001002000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 65, 66, 74, 77, 78, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 62, 63, 65, 66, 74, 77, 78, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3667 (start 23) gridSmall88x33039 := runSmall88x33039

theorem grid : Lift.gate 88 14 23 frame split 33579
    (Carrier.stop 88 schedule gridSmall88x33039) = true := by decide +kernel

theorem entered : Lift.Entry rule 33579 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 33579 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=33579) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (33579+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=33579) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 33579 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x33039
