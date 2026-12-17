import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall43x440977 43 0x400500600700800900a000001000001000000000000001002003004000001002003004000001002003004000001002003004000001002003004000001002003 65 "" 16384 107577
#last_grid gridSmall43x440977 runSmall43x440977

namespace Small43x440977
def rule := Lift.literal 42 [3, 8, 13, 18, 23, 28, 29, 30, 31, 33, 35]
def split : Second.Split 3 := ⟨0,1,1,0,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-58,-55),.south⟩
def schedule := 0x400500600700800900a000001000001000000000000001002003004000001002003004000001002003004000001002003004000001002003004000001002003

theorem valid : Carrier.Law rule 43 schedule :=
  Lift.checked (k:=42) (rs:=[3, 8, 13, 18, 23, 28, 29, 30, 31, 33, 35]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 3 rule :=
  Lift.compatible (k:=42) (rs:=[3, 8, 13, 18, 23, 28, 29, 30, 31, 33, 35]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 43 schedule 107577 (start 65) gridSmall43x440977 := runSmall43x440977

theorem grid : Lift.gate 43 24 65 frame split 441231
    (Carrier.stop 43 schedule gridSmall43x440977) = true := by decide +kernel

theorem entered : Lift.Entry rule 441231 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 441231 (Lift.period 3) = turns split :=
  Lift.order (m:=3) (d:=split) (F:=frame) (w:=rule) (T:=441231) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (441231+i)) 332 (-2,-2) :=
  Lift.carried (m:=3) (d:=split) (F:=frame) (w:=rule) (T:=441231) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 441231 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small43x440977
