import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x21311 64 0x600700800900a000001000000000000001002003004005000001002000001000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 17 "" 16384 3373
#last_grid gridSmall64x21311 runSmall64x21311

namespace Small64x21311
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 42, 44, 47, 53, 54, 55, 56, 58]
def split : Second.Split 5 := ⟨0,0,0,2,3,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,-14),.east⟩
def schedule := 0x600700800900a000001000000000000001002003004005000001002000001000001002000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 42, 44, 47, 53, 54, 55, 56, 58]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 42, 44, 47, 53, 54, 55, 56, 58]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 3373 (start 17) gridSmall64x21311 := runSmall64x21311

theorem grid : Lift.gate 64 15 17 frame split 21732
    (Carrier.stop 64 schedule gridSmall64x21311) = true := by decide +kernel

theorem entered : Lift.Entry rule 21732 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 21732 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=21732) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (21732+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=21732) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 21732 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x21311
