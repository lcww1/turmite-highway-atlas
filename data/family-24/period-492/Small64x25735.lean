import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x25735 64 0x1002003004005006007008000000000001002003000000001002000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 23 "" 16384 4237
#last_grid gridSmall64x25735 runSmall64x25735

namespace Small64x25735
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 42, 43, 46, 47, 51, 52, 53, 62, 63]
def split : Second.Split 5 := ⟨1,3,5,1,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(6,-20),.east⟩
def schedule := 0x1002003004005006007008000000000001002003000000001002000000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 46, 47, 51, 52, 53, 62, 63]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 42, 43, 46, 47, 51, 52, 53, 62, 63]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 4237 (start 23) gridSmall64x25735 := runSmall64x25735

theorem grid : Lift.gate 64 14 23 frame split 26092
    (Carrier.stop 64 schedule gridSmall64x25735) = true := by decide +kernel

theorem entered : Lift.Entry rule 26092 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 26092 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=26092) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (26092+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=26092) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 26092 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x25735
