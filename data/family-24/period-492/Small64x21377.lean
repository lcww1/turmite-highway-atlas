import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x21377 64 0x1000001002003004000001002003000001002003000001002000000000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 29 "" 16384 3618
#last_grid gridSmall64x21377 runSmall64x21377

namespace Small64x21377
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 44, 47, 51, 55, 60, 62, 63]
def split : Second.Split 5 := ⟨1,0,5,1,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-13),.east⟩
def schedule := 0x1000001002003004000001002003000001002003000001002000000000000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 44, 47, 51, 55, 60, 62, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 42, 43, 44, 47, 51, 55, 60, 62, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 3618 (start 29) gridSmall64x21377 := runSmall64x21377

theorem grid : Lift.gate 64 17 29 frame split 21774
    (Carrier.stop 64 schedule gridSmall64x21377) = true := by decide +kernel

theorem entered : Lift.Entry rule 21774 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 21774 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=21774) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (21774+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=21774) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 21774 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x21377
