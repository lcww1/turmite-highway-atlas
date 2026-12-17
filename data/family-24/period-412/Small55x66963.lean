import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x66963 55 0x5000000000001002000000001000001002000001000001000000000000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 34 "" 16384 16802
#last_grid gridSmall55x66963 runSmall55x66963

namespace Small55x66963
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 38, 40, 42, 45, 47, 48, 51, 52, 53]
def split : Second.Split 4 := ⟨1,0,1,0,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,7),.north⟩
def schedule := 0x5000000000001002000000001000001002000001000001000000000000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 38, 40, 42, 45, 47, 48, 51, 52, 53]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 36, 37, 38, 40, 42, 45, 47, 48, 51, 52, 53]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 16802 (start 34) gridSmall55x66963 := runSmall55x66963

theorem grid : Lift.gate 55 29 34 frame split 67327
    (Carrier.stop 55 schedule gridSmall55x66963) = true := by decide +kernel

theorem entered : Lift.Entry rule 67327 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 67327 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=67327) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (67327+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=67327) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 67327 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x66963
