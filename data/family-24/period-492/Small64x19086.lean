import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x19086 64 0x6007008000000001002000000001002000000001002003004005006007008000001002003004005006007008000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 22 "" 16384 2702
#last_grid gridSmall64x19086 runSmall64x19086

namespace Small64x19086
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 42, 51, 52, 55, 56, 59, 60]
def split : Second.Split 5 := ⟨2,3,4,0,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-14),.south⟩
def schedule := 0x6007008000000001002000000001002000000001002003004005006007008000001002003004005006007008000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 42, 51, 52, 55, 56, 59, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 42, 51, 52, 55, 56, 59, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 2702 (start 22) gridSmall64x19086 := runSmall64x19086

theorem grid : Lift.gate 64 16 22 frame split 19549
    (Carrier.stop 64 schedule gridSmall64x19086) = true := by decide +kernel

theorem entered : Lift.Entry rule 19549 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 19549 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=19549) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (19549+i)) 492 (-2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=19549) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 19549 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x19086
