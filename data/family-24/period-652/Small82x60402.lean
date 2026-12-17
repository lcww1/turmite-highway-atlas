import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall82x60402 82 0x100200300000100000100000100000000100200000100200000000000100000100200000100200300400500600700800900a00b00c00d000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007 24 "" 16384 7693
#last_grid gridSmall82x60402 runSmall82x60402

namespace Small82x60402
def rule := Lift.literal 81 [7, 16, 25, 34, 43, 57, 60, 62, 63, 64, 67, 70, 71, 73, 75, 77, 81]
def split : Second.Split 7 := ⟨4,1,5,0,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,36),.north⟩
def schedule := 0x100200300000100000100000100000000100200000100200000000000100000100200000100200300400500600700800900a00b00c00d000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007008000001002003004005006007

theorem valid : Carrier.Law rule 82 schedule :=
  Lift.checked (k:=81) (rs:=[7, 16, 25, 34, 43, 57, 60, 62, 63, 64, 67, 70, 71, 73, 75, 77, 81]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 7 rule :=
  Lift.compatible (k:=81) (rs:=[7, 16, 25, 34, 43, 57, 60, 62, 63, 64, 67, 70, 71, 73, 75, 77, 81]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 82 schedule 7693 (start 24) gridSmall82x60402 := runSmall82x60402

theorem grid : Lift.gate 82 13 24 frame split 60885
    (Carrier.stop 82 schedule gridSmall82x60402) = true := by decide +kernel

theorem entered : Lift.Entry rule 60885 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 60885 (Lift.period 7) = turns split :=
  Lift.order (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=60885) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (60885+i)) 652 (2,2) :=
  Lift.carried (m:=7) (d:=split) (F:=frame) (w:=rule) (T:=60885) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 60885 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small82x60402
