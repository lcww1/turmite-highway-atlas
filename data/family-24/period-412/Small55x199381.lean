import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x199381 55 0x1000000001000001000001002000001000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 34 "" 16384 52558
#last_grid gridSmall55x199381 runSmall55x199381

namespace Small55x199381
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 35, 36, 38, 41, 43, 45, 46, 48, 49, 50, 51, 52, 53, 54]
def split : Second.Split 4 := ⟨1,2,0,0,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(48,11),.north⟩
def schedule := 0x1000000001000001000001002000001000000001002003004005006000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 35, 36, 38, 41, 43, 45, 46, 48, 49, 50, 51, 52, 53, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 35, 36, 38, 41, 43, 45, 46, 48, 49, 50, 51, 52, 53, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 52558 (start 34) gridSmall55x199381 := runSmall55x199381

theorem grid : Lift.gate 55 58 34 frame split 199723
    (Carrier.stop 55 schedule gridSmall55x199381) = true := by decide +kernel

theorem entered : Lift.Entry rule 199723 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 199723 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=199723) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (199723+i)) 412 (2,2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=199723) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 199723 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x199381
