import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall62x47133 62 0x6000000001002000001000000001002000000001000000001000000000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005 30 "" 16384 9229
#last_grid gridSmall62x47133 runSmall62x47133

namespace Small62x47133
def rule := Lift.literal 61 [5, 12, 19, 26, 33, 41, 42, 43, 44, 46, 47, 49, 50, 53, 54, 56, 59, 60]
def split : Second.Split 5 := ⟨2,2,3,0,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-25,11),.west⟩
def schedule := 0x6000000001002000001000000001002000000001000000001000000000000001002003004005006007000001002003004005006000001002003004005006000001002003004005006000001002003004005006000001002003004005

theorem valid : Carrier.Law rule 62 schedule :=
  Lift.checked (k:=61) (rs:=[5, 12, 19, 26, 33, 41, 42, 43, 44, 46, 47, 49, 50, 53, 54, 56, 59, 60]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 5 rule :=
  Lift.compatible (k:=61) (rs:=[5, 12, 19, 26, 33, 41, 42, 43, 44, 46, 47, 49, 50, 53, 54, 56, 59, 60]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 62 schedule 9229 (start 30) gridSmall62x47133 := runSmall62x47133

theorem grid : Lift.gate 62 30 30 frame split 47506
    (Carrier.stop 62 schedule gridSmall62x47133) = true := by decide +kernel

theorem entered : Lift.Entry rule 47506 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 47506 (Lift.period 5) = turns split :=
  Lift.order (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=47506) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (47506+i)) 492 (-2,2) :=
  Lift.carried (m:=5) (d:=split) (F:=frame) (w:=rule) (T:=47506) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 47506 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small62x47133
