import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x31507 64 0x6007008000000000000000000000001002003004000000001000001002000001000001000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 18 "" 16384 5864
#last_grid gridSmall64x31507 runSmall64x31507

namespace Small64x31507
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 41, 43, 46, 48, 49, 54, 55, 56, 57, 58, 59, 60]
def split : Second.Split 5 := ⟨0,3,3,2,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0x6007008000000000000000000000001002003004000000001000001002000001000001000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 41, 43, 46, 48, 49, 54, 55, 56, 57, 58, 59, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 41, 43, 46, 48, 49, 54, 55, 56, 57, 58, 59, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 5864 (start 18) gridSmall64x31507 := runSmall64x31507

theorem grid : Lift.gate 64 22 18 frame split 31661
    (Carrier.stop 64 schedule gridSmall64x31507) = true := by decide +kernel

theorem entered : Lift.Entry rule 31661 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 31661 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=31661) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (31661+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=31661) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 31661 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x31507
