import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x21406 64 0x100200000000100000000100000100000000000100200000100000100200300400500600700800900a000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 23 "" 16384 3283
#last_grid gridSmall64x21406 runSmall64x21406

namespace Small64x21406
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 44, 46, 49, 50, 51, 53, 55, 56, 58, 59, 62, 63]
def split : Second.Split 5 := ⟨1,3,0,1,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0x100200000000100000000100000100000000000100200000100000100200300400500600700800900a000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 44, 46, 49, 50, 51, 53, 55, 56, 58, 59, 62, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 44, 46, 49, 50, 51, 53, 55, 56, 58, 59, 62, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 3283 (start 23) gridSmall64x21406 := runSmall64x21406

theorem grid : Lift.gate 64 13 23 frame split 21761
    (Carrier.stop 64 schedule gridSmall64x21406) = true := by decide +kernel

theorem entered : Lift.Entry rule 21761 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 21761 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=21761) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (21761+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=21761) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 21761 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x21406
