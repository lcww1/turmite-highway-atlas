import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x32898 82 0x8009000000001002003004000000001000001000000000000000000000000001000001000001002000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 26 "" 16384 5008
#last_grid gridSmall82x32898 runSmall82x32898

namespace Small82x32898
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 52, 53, 54, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 70, 72, 73, 78, 79]
def split : Second.Split 7 := ⟨4,0,3,0,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-19,-10),.south⟩
def schedule := 0x8009000000001002003004000000001000001000000000000000000000000001000001000001002000000000000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 70, 72, 73, 78, 79]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 52, 53, 54, 57, 59, 61, 62, 63, 64, 65, 66, 67, 68, 70, 72, 73, 78, 79]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 5008 (start 26) gridSmall82x32898 := runSmall82x32898

theorem grid : Lift.gate 82 22 26 frame split 33065
    (Carrier.stop 82 schedule gridSmall82x32898) = true := by decide +kernel

theorem entered : Lift.Entry rule 33065 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 33065 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=33065) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (33065+i)) 652 (-2,-2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=33065) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 33065 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x32898
