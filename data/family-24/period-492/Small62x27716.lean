import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall62x27716 62 0x6007008000000001002003004000001000001000000001002003004005006000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 22 "" 16384 4133
#last_grid gridSmall62x27716 runSmall62x27716

namespace Small62x27716
def rule := Lift.literal 61 [5, 12, 19, 26, 33, 39, 40, 47, 48, 50, 52, 57, 58]
def split : Second.Split 5 := ⟨2,2,2,0,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,-18),.east⟩
def schedule := 0x6007008000000001002003004000001000001000000001002003004005006000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 62 schedule :=
  Lift.checked (k:=61) (rs:=[5, 12, 19, 26, 33, 39, 40, 47, 48, 50, 52, 57, 58]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=61) (rs:=[5, 12, 19, 26, 33, 39, 40, 47, 48, 50, 52, 57, 58]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 62 schedule 4133 (start 22) gridSmall62x27716 := runSmall62x27716

theorem grid : Lift.gate 62 19 22 frame split 27936
    (Carrier.stop 62 schedule gridSmall62x27716) = true := by decide +kernel

theorem entered : Lift.Entry rule 27936 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 27936 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=27936) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (27936+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=27936) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 27936 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small62x27716
