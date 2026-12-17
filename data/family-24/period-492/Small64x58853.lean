import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x58853 64 0x1002003000001000000000000001002003000001000001002000001000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 27 "" 16384 10771
#last_grid gridSmall64x58853 runSmall64x58853

namespace Small64x58853
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 41, 43, 46, 48, 52, 53, 54, 55, 57, 61, 62, 63]
def split : Second.Split 5 := ⟨1,1,0,1,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,0),.east⟩
def schedule := 0x1002003000001000000000000001002003000001000001002000001000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 41, 43, 46, 48, 52, 53, 54, 55, 57, 61, 62, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 41, 43, 46, 48, 52, 53, 54, 55, 57, 61, 62, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 10771 (start 27) gridSmall64x58853 := runSmall64x58853

theorem grid : Lift.gate 64 34 27 frame split 59224
    (Carrier.stop 64 schedule gridSmall64x58853) = true := by decide +kernel

theorem entered : Lift.Entry rule 59224 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 59224 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=59224) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (59224+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=59224) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 59224 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x58853
