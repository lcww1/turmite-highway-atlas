import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x26010 88 0x9000000001000001002000001000000000001000001002000001000000001002000000000001000001002000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 11 "" 16384 3015
#last_grid gridSmall88x26010 runSmall88x26010

namespace Small88x26010
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 57, 58, 61, 63, 64, 65, 68, 69, 71, 74, 76, 77, 78, 80, 83, 85, 86]
def split : Second.Split 8 := ⟨2,5,1,3,1,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,-27),.south⟩
def schedule := 0x9000000001000001002000001000000000001000001002000001000000001002000000000001000001002000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 61, 63, 64, 65, 68, 69, 71, 74, 76, 77, 78, 80, 83, 85, 86]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 57, 58, 61, 63, 64, 65, 68, 69, 71, 74, 76, 77, 78, 80, 83, 85, 86]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 3015 (start 11) gridSmall88x26010 := runSmall88x26010

theorem grid : Lift.gate 88 13 11 frame split 26555
    (Carrier.stop 88 schedule gridSmall88x26010) = true := by decide +kernel

theorem entered : Lift.Entry rule 26555 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 26555 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=26555) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (26555+i)) 732 (-2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=26555) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 26555 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x26010
