import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall88x37555 88 0x900a000001000000001002003004000001002000000001000001000000000000000001002000000001002000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 26 "" 16384 4409
#last_grid gridSmall88x37555 runSmall88x37555

namespace Small88x37555
def rule := Lift.literal 87 [8, 18, 28, 38, 48, 58, 61, 62, 65, 66, 67, 68, 69, 71, 73, 74, 77, 82, 83, 85]
def split : Second.Split 8 := ⟨5,6,4,0,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,9),.west⟩
def schedule := 0x900a000001000000001002003004000001002000000001000001000000000000000001002000000001002000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 88 schedule :=
  Lift.checked (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 61, 62, 65, 66, 67, 68, 69, 71, 73, 74, 77, 82, 83, 85]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=87) (rs:=[8, 18, 28, 38, 48, 58, 61, 62, 65, 66, 67, 68, 69, 71, 73, 74, 77, 82, 83, 85]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 88 schedule 4409 (start 26) gridSmall88x37555 := runSmall88x37555

theorem grid : Lift.gate 88 32 26 frame split 37782
    (Carrier.stop 88 schedule gridSmall88x37555) = true := by decide +kernel

theorem entered : Lift.Entry rule 37782 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 37782 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=37782) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (37782+i)) 732 (-2,2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=37782) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 37782 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small88x37555
