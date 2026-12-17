import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x43929 82 0x100200300400500000000000000100000000100200300000100200300000100000000000100200000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 16 "" 16384 6125
#last_grid gridSmall82x43929 runSmall82x43929

namespace Small82x43929
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 54, 57, 58, 59, 61, 65, 69, 70, 72, 73, 74, 75, 81]
def split : Second.Split 7 := ⟨0,0,6,4,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,23),.west⟩
def schedule := 0x100200300400500000000000000100000000100200300000100200300000100000000000100200000100200300400500600700800900a000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 54, 57, 58, 59, 61, 65, 69, 70, 72, 73, 74, 75, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 54, 57, 58, 59, 61, 65, 69, 70, 72, 73, 74, 75, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 6125 (start 16) gridSmall82x43929 := runSmall82x43929

theorem grid : Lift.gate 82 15 16 frame split 44114
    (Carrier.stop 82 schedule gridSmall82x43929) = true := by decide +kernel

theorem entered : Lift.Entry rule 44114 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 44114 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=44114) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (44114+i)) 652 (-2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=44114) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 44114 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x43929
