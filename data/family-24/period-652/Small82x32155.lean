import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x32155 82 0x1002000000001002003000001002003000000001002003004000000001002000000001000001000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 21 "" 16384 4534
#last_grid gridSmall82x32155 runSmall82x32155

namespace Small82x32155
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 52, 54, 56, 57, 60, 61, 66, 67, 71, 75, 76, 79, 80, 81]
def split : Second.Split 7 := ⟨4,0,4,0,5,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,13),.north⟩
def schedule := 0x1002000000001002003000001002003000000001002003004000000001002000000001000001000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 54, 56, 57, 60, 61, 66, 67, 71, 75, 76, 79, 80, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 52, 54, 56, 57, 60, 61, 66, 67, 71, 75, 76, 79, 80, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 4534 (start 21) gridSmall82x32155 := runSmall82x32155

theorem grid : Lift.gate 82 16 21 frame split 32951
    (Carrier.stop 82 schedule gridSmall82x32155) = true := by decide +kernel

theorem entered : Lift.Entry rule 32951 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 32951 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=32951) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (32951+i)) 652 (2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=32951) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 32951 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x32155
