import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x44471 64 0x6007008009000000000000001000000000000000000000000000001002003004005000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 18 "" 16384 8287
#last_grid gridSmall64x44471 runSmall64x44471

namespace Small64x44471
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 40, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59]
def split : Second.Split 5 := ⟨2,3,1,0,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,-20),.east⟩
def schedule := 0x6007008009000000000000001000000000000000000000000000001002003004005000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 8287 (start 18) gridSmall64x44471 := runSmall64x44471

theorem grid : Lift.gate 64 15 18 frame split 44828
    (Carrier.stop 64 schedule gridSmall64x44471) = true := by decide +kernel

theorem entered : Lift.Entry rule 44828 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 44828 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=44828) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (44828+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=44828) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 44828 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x44471
