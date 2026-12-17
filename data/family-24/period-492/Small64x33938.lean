import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x33938 64 0x600700800900a000001002000000001000000001002000001002000000000001002003000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 21 "" 16384 6012
#last_grid gridSmall64x33938 runSmall64x33938

namespace Small64x33938
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 43, 44, 45, 48, 51, 52, 54, 55, 58]
def split : Second.Split 5 := ⟨1,2,0,1,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,14),.west⟩
def schedule := 0x600700800900a000001002000000001000000001002000001002000000000001002003000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 43, 44, 45, 48, 51, 52, 54, 55, 58]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 43, 44, 45, 48, 51, 52, 54, 55, 58]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 6012 (start 21) gridSmall64x33938 := runSmall64x33938

theorem grid : Lift.gate 64 16 21 frame split 34308
    (Carrier.stop 64 schedule gridSmall64x33938) = true := by decide +kernel

theorem entered : Lift.Entry rule 34308 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 34308 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=34308) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (34308+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=34308) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 34308 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x33938
