import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x55208 64 0x6007008009000001000001000001002003004000001000001000001002000001002003000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 46 "" 16384 8832
#last_grid gridSmall64x55208 runSmall64x55208

namespace Small64x55208
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 43, 46, 48, 50, 55, 57, 59]
def split : Second.Split 5 := ⟨0,3,3,2,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-39,2),.south⟩
def schedule := 0x6007008009000001000001000001002003004000001000001000001002000001002003000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 43, 46, 48, 50, 55, 57, 59]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 43, 46, 48, 50, 55, 57, 59]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 8832 (start 46) gridSmall64x55208 := runSmall64x55208

theorem grid : Lift.gate 64 35 46 frame split 55581
    (Carrier.stop 64 schedule gridSmall64x55208) = true := by decide +kernel

theorem entered : Lift.Entry rule 55581 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 55581 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=55581) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (55581+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=55581) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 55581 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x55208
