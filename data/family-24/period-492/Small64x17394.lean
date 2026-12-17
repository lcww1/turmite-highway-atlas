import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x17394 64 0x6000000001002003000000000001000001000000001002003004005000000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 22 "" 16384 2816
#last_grid gridSmall64x17394 runSmall64x17394

namespace Small64x17394
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 42, 43, 44, 50, 51, 53, 55, 56, 57, 61, 62]
def split : Second.Split 5 := ⟨0,2,4,2,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,17),.north⟩
def schedule := 0x6000000001002003000000000001000001000000001002003004005000000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 44, 50, 51, 53, 55, 56, 57, 61, 62]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 44, 50, 51, 53, 55, 56, 57, 61, 62]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 2816 (start 22) gridSmall64x17394 := runSmall64x17394

theorem grid : Lift.gate 64 14 22 frame split 17815
    (Carrier.stop 64 schedule gridSmall64x17394) = true := by decide +kernel

theorem entered : Lift.Entry rule 17815 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 17815 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=17815) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (17815+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=17815) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 17815 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x17394
