import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x42586 82 0x8000001002003004000001002000001002003004005006000000000000001000001002003000000001000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 23 "" 16384 6002
#last_grid gridSmall82x42586 runSmall82x42586

namespace Small82x42586
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 51, 53, 55, 56, 60, 62, 63, 64, 65, 72, 75, 80]
def split : Second.Split 7 := ⟨0,4,3,4,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,29),.north⟩
def schedule := 0x8000001002003004000001002000001002003004005006000000000000001000001002003000000001000001000001002003004005006007000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 53, 55, 56, 60, 62, 63, 64, 65, 72, 75, 80]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 51, 53, 55, 56, 60, 62, 63, 64, 65, 72, 75, 80]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 6002 (start 23) gridSmall82x42586 := runSmall82x42586

theorem grid : Lift.gate 82 13 23 frame split 43079
    (Carrier.stop 82 schedule gridSmall82x42586) = true := by decide +kernel

theorem entered : Lift.Entry rule 43079 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 43079 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=43079) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (43079+i)) 652 (2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=43079) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 43079 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x42586
