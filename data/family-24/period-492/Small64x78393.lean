import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x78393 64 0x100200000100200300400500600700800900a000000000001000001000001000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 27 "" 16384 13367
#last_grid gridSmall64x78393 runSmall64x78393

namespace Small64x78393
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 41, 43, 45, 47, 48, 49, 60, 63]
def split : Second.Split 5 := ⟨0,3,0,2,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(27,32),.north⟩
def schedule := 0x100200000100200300400500600700800900a000000000001000001000001000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 41, 43, 45, 47, 48, 49, 60, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 41, 43, 45, 47, 48, 49, 60, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 13367 (start 27) gridSmall64x78393 := runSmall64x78393

theorem grid : Lift.gate 64 16 27 frame split 78853
    (Carrier.stop 64 schedule gridSmall64x78393) = true := by decide +kernel

theorem entered : Lift.Entry rule 78853 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 78853 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=78853) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (78853+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=78853) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 78853 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x78393
