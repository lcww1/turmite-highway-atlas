import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x28880 82 0x100000000000100200300000100200300400000000000100000000100000100200300400500600700800900a00b00c00d00e00f010000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 19 "" 16384 3196
#last_grid gridSmall82x28880 runSmall82x28880

namespace Small82x28880
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 60, 62, 63, 65, 66, 67, 72, 76, 77, 78, 80, 81]
def split : Second.Split 7 := ⟨3,1,0,1,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,20),.west⟩
def schedule := 0x100000000000100200300000100200300400000000000100000000100000100200300400500600700800900a00b00c00d00e00f010000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 60, 62, 63, 65, 66, 67, 72, 76, 77, 78, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 60, 62, 63, 65, 66, 67, 72, 76, 77, 78, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 3196 (start 19) gridSmall82x28880 := runSmall82x28880

theorem grid : Lift.gate 82 16 19 frame split 29096
    (Carrier.stop 82 schedule gridSmall82x28880) = true := by decide +kernel

theorem entered : Lift.Entry rule 29096 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 29096 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=29096) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (29096+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=29096) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 29096 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x28880
