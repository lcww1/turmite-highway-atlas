import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall61x39427 61 0x6000001002003004005006000001000000001000000001000000000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 24 "" 16384 7328
#last_grid gridSmall61x39427 runSmall61x39427

namespace Small61x39427
def rule := Lift.literal 60 [5, 12, 19, 26, 33, 41, 42, 43, 44, 46, 47, 49, 50, 52, 59]
def split : Second.Split 5 := ⟨2,3,5,0,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,13),.north⟩
def schedule := 0x6000001002003004005006000001000000001000000001000000000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 61 schedule :=
  Lift.checked (k:=60) (rs:=[5, 12, 19, 26, 33, 41, 42, 43, 44, 46, 47, 49, 50, 52, 59]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=60) (rs:=[5, 12, 19, 26, 33, 41, 42, 43, 44, 46, 47, 49, 50, 52, 59]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 61 schedule 7328 (start 24) gridSmall61x39427 := runSmall61x39427

theorem grid : Lift.gate 61 20 24 frame split 39775
    (Carrier.stop 61 schedule gridSmall61x39427) = true := by decide +kernel

theorem entered : Lift.Entry rule 39775 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 39775 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=39775) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (39775+i)) 492 (2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=39775) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 39775 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small61x39427
