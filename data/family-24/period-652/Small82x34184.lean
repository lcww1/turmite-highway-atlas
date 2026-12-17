import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x34184 82 0x100000000000000000100200300400500000000100000000000000100200000100000100000100200300400500600700800900a00b00c000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 28 "" 16384 4233
#last_grid gridSmall82x34184 runSmall82x34184

namespace Small82x34184
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 56, 58, 60, 63, 64, 65, 66, 68, 69, 75, 76, 77, 78, 79, 81]
def split : Second.Split 7 := ⟨1,5,0,3,0,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,21),.west⟩
def schedule := 0x100000000000000000100200300400500000000100000000000000100200000100000100000100200300400500600700800900a00b00c000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 56, 58, 60, 63, 64, 65, 66, 68, 69, 75, 76, 77, 78, 79, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 56, 58, 60, 63, 64, 65, 66, 68, 69, 75, 76, 77, 78, 79, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 4233 (start 28) gridSmall82x34184 := runSmall82x34184

theorem grid : Lift.gate 82 15 28 frame split 34742
    (Carrier.stop 82 schedule gridSmall82x34184) = true := by decide +kernel

theorem entered : Lift.Entry rule 34742 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 34742 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=34742) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (34742+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=34742) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 34742 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x34184
