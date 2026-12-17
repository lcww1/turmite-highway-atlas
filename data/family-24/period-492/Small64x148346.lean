import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall64x148346 64 0x600700800900a00b00c00d00e000000000001002003004000000001002000000000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 26 "" 16384 27695
#last_grid gridSmall64x148346 runSmall64x148346

namespace Small64x148346
def rule := Lift.literal 63 [5, 12, 19, 26, 33, 40, 41, 42, 43, 46, 47, 52, 53, 54]
def split : Second.Split 5 := ⟨1,0,3,1,3,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(53,22),.north⟩
def schedule := 0x600700800900a00b00c00d00e000000000001002003004000000001002000000000000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 64 schedule :=
  Lift.checked (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 41, 42, 43, 46, 47, 52, 53, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=63) (rs:=[5, 12, 19, 26, 33, 40, 41, 42, 43, 46, 47, 52, 53, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 64 schedule 27695 (start 26) gridSmall64x148346 := runSmall64x148346

theorem grid : Lift.gate 64 21 26 frame split 148725
    (Carrier.stop 64 schedule gridSmall64x148346) = true := by decide +kernel

theorem entered : Lift.Entry rule 148725 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 148725 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=148725) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (148725+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=148725) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 148725 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small64x148346
