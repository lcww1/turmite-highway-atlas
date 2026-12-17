import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x39855 64 0x6000001000000000000000001000001002000000000001002003004000001002000001000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 27 "" 16384 7677
#last_grid gridSmall64x39855 runSmall64x39855

namespace Small64x39855
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 41, 44, 49, 50, 51, 54, 56, 57, 58, 59, 60, 62]
def split : Second.Split 5 := ⟨2,2,4,0,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,26),.north⟩
def schedule := 0x6000001000000000000000001000001002000000000001002003004000001002000001000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 41, 44, 49, 50, 51, 54, 56, 57, 58, 59, 60, 62]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 41, 44, 49, 50, 51, 54, 56, 57, 58, 59, 60, 62]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 7677 (start 27) gridSmall64x39855 := runSmall64x39855

theorem grid : Lift.gate 64 16 27 frame split 40213
    (Carrier.stop 64 schedule gridSmall64x39855) = true := by decide +kernel

theorem entered : Lift.Entry rule 40213 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 40213 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=40213) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (40213+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=40213) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 40213 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x39855
