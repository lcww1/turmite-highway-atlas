import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x65144 82 0x8000001000000001002000001000001002003004000001000001000000001000001002000001000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 38 "" 16384 11138
#last_grid gridSmall82x65144 runSmall82x65144

namespace Small82x65144
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 55, 57, 60, 62, 63, 65, 67, 72, 74, 77, 78, 80]
def split : Second.Split 7 := ⟨0,0,3,4,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-31,-4),.south⟩
def schedule := 0x8000001000000001002000001000001002003004000001000001000000001000001002000001000001000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 57, 60, 62, 63, 65, 67, 72, 74, 77, 78, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 55, 57, 60, 62, 63, 65, 67, 72, 74, 77, 78, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 11138 (start 38) gridSmall82x65144 := runSmall82x65144

theorem grid : Lift.gate 82 23 38 frame split 65709
    (Carrier.stop 82 schedule gridSmall82x65144) = true := by decide +kernel

theorem entered : Lift.Entry rule 65709 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 65709 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=65709) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (65709+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=65709) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 65709 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x65144
