import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x26814 64 0x600000000100200300400000000100000100000000000100200000100000100200300400500600700800900a000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 30 "" 16384 3991
#last_grid gridSmall64x26814 runSmall64x26814

namespace Small64x26814
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 44, 46, 49, 50, 51, 53, 55, 56, 61, 62]
def split : Second.Split 5 := ⟨1,3,0,1,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0x600000000100200300400000000100000100000000000100200000100000100200300400500600700800900a000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 44, 46, 49, 50, 51, 53, 55, 56, 61, 62]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 44, 46, 49, 50, 51, 53, 55, 56, 61, 62]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 3991 (start 30) gridSmall64x26814 := runSmall64x26814

theorem grid : Lift.gate 64 13 30 frame split 27169
    (Carrier.stop 64 schedule gridSmall64x26814) = true := by decide +kernel

theorem entered : Lift.Entry rule 27169 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 27169 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=27169) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (27169+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=27169) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 27169 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x26814
