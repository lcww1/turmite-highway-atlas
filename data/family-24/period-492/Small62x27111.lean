import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall62x27111 62 0x6000001000000001002000000001002000001000000000001000001002000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 26 "" 16384 4829
#last_grid gridSmall62x27111 runSmall62x27111

namespace Small62x27111
def rule := Lift.literal 61 [5, 12, 19, 26, 33, 39, 40, 41, 44, 46, 47, 48, 50, 53, 54, 57, 58, 60]
def split : Second.Split 5 := ⟨2,0,5,0,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(3,13),.west⟩
def schedule := 0x6000001000000001002000000001002000001000000000001000001002000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 62 schedule :=
  Lift.checked (k:=61) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 44, 46, 47, 48, 50, 53, 54, 57, 58, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=61) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 44, 46, 47, 48, 50, 53, 54, 57, 58, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 62 schedule 4829 (start 26) gridSmall62x27111 := runSmall62x27111

theorem grid : Lift.gate 62 16 26 frame split 27214
    (Carrier.stop 62 schedule gridSmall62x27111) = true := by decide +kernel

theorem entered : Lift.Entry rule 27214 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 27214 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=27214) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (27214+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=27214) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 27214 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small62x27111
