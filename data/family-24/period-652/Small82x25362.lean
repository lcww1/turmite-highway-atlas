import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x25362 82 0x8009000000001000001002000001002003004005000000000000001000000000001000000001002000001000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 21 "" 16384 3621
#last_grid gridSmall82x25362 runSmall82x25362

namespace Small82x25362
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 52, 54, 57, 58, 60, 61, 62, 64, 65, 66, 67, 73, 76, 78, 79]
def split : Second.Split 7 := ⟨3,0,0,1,5,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,14),.north⟩
def schedule := 0x8009000000001000001002000001002003004005000000000000001000000000001000000001002000001000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 54, 57, 58, 60, 61, 62, 64, 65, 66, 67, 73, 76, 78, 79]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 54, 57, 58, 60, 61, 62, 64, 65, 66, 67, 73, 76, 78, 79]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 3621 (start 21) gridSmall82x25362 := runSmall82x25362

theorem grid : Lift.gate 82 17 21 frame split 25973
    (Carrier.stop 82 schedule gridSmall82x25362) = true := by decide +kernel

theorem entered : Lift.Entry rule 25973 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 25973 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=25973) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (25973+i)) 652 (2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=25973) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 25973 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x25362
