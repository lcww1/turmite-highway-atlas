import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x20797 82 0x8000001000000000000001002000000000001002003000000001002000001002003004000000000000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 14 "" 16384 2974
#last_grid gridSmall82x20797 runSmall82x20797

namespace Small82x20797
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 56, 57, 62, 65, 66, 70, 71, 72, 75, 76, 77, 78, 80]
def split : Second.Split 7 := ⟨4,0,1,0,5,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,10),.west⟩
def schedule := 0x8000001000000000000001002000000000001002003000000001002000001002003004000000000000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 56, 57, 62, 65, 66, 70, 71, 72, 75, 76, 77, 78, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 55, 56, 57, 62, 65, 66, 70, 71, 72, 75, 76, 77, 78, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 2974 (start 14) gridSmall82x20797 := runSmall82x20797

theorem grid : Lift.gate 82 15 14 frame split 21060
    (Carrier.stop 82 schedule gridSmall82x20797) = true := by decide +kernel

theorem entered : Lift.Entry rule 21060 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 21060 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=21060) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (21060+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=21060) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 21060 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x20797
