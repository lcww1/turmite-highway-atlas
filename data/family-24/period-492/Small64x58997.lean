import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x58997 64 0x6007008000001002000001000000001002003004005006007008000000001000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 28 "" 16384 8967
#last_grid gridSmall64x58997 runSmall64x58997

namespace Small64x58997
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 41, 42, 44, 45, 54, 55, 57, 60]
def split : Second.Split 5 := ⟨1,2,4,1,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(8,-16),.east⟩
def schedule := 0x6007008000001002000001000000001002003004005006007008000000001000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 41, 42, 44, 45, 54, 55, 57, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 41, 42, 44, 45, 54, 55, 57, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 8967 (start 28) gridSmall64x58997 := runSmall64x58997

theorem grid : Lift.gate 64 15 28 frame split 59120
    (Carrier.stop 64 schedule gridSmall64x58997) = true := by decide +kernel

theorem entered : Lift.Entry rule 59120 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 59120 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=59120) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (59120+i)) 492 (2,-2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=59120) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 59120 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x58997
