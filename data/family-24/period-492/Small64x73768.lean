import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x73768 64 0x6007008009000000001000000000000000001002000001000000001002003004000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 27 "" 16384 14203
#last_grid gridSmall64x73768 runSmall64x73768

namespace Small64x73768
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 39, 40, 41, 46, 47, 49, 52, 53, 54, 55, 56, 58, 59]
def split : Second.Split 5 := ⟨1,0,2,1,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-20,-17),.south⟩
def schedule := 0x6007008009000000001000000000000000001002000001000000001002003004000000000001002003004005000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 46, 47, 49, 52, 53, 54, 55, 56, 58, 59]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 39, 40, 41, 46, 47, 49, 52, 53, 54, 55, 56, 58, 59]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 14203 (start 27) gridSmall64x73768 := runSmall64x73768

theorem grid : Lift.gate 64 24 27 frame split 74223
    (Carrier.stop 64 schedule gridSmall64x73768) = true := by decide +kernel

theorem entered : Lift.Entry rule 74223 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 74223 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=74223) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (74223+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=74223) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 74223 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x73768
