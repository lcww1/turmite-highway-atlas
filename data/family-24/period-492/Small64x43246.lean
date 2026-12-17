import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x43246 64 0x1002003004005006000001000001000001002000001002003000000000000000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 26 "" 16384 7745
#last_grid gridSmall64x43246 runSmall64x43246

namespace Small64x43246
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 40, 41, 42, 43, 44, 45, 49, 52, 54, 56, 63]
def split : Second.Split 5 := ⟨1,1,0,1,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-20),.east⟩
def schedule := 0x1002003004005006000001000001000001002000001002003000000000000000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 41, 42, 43, 44, 45, 49, 52, 54, 56, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 41, 42, 43, 44, 45, 49, 52, 54, 56, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 7745 (start 26) gridSmall64x43246 := runSmall64x43246

theorem grid : Lift.gate 64 21 26 frame split 43636
    (Carrier.stop 64 schedule gridSmall64x43246) = true := by decide +kernel

theorem entered : Lift.Entry rule 43636 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 43636 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=43636) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (43636+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=43636) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 43636 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x43246
