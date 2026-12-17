import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall43x10797794 43 0x4000001000000001002003000001002000001002003004005006007000001002003004000001002003004000001002003004000001002003004000001002003 164 "" 16384 2424759
#last_grid gridSmall43x10797794 runSmall43x10797794

namespace Small43x10797794
def rule := Lift.literal 42 [3, 8, 13, 18, 23, 31, 34, 38, 39, 41]
def split : Second.Split 3 := ⟨0,1,2,0,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-40,-167),.south⟩
def schedule := 0x4000001000000001002003000001002000001002003004005006007000001002003004000001002003004000001002003004000001002003004000001002003

theorem valid : Carrier.Law rule 43 schedule :=
  Lift.checked (k:=42) (rs:=[3, 8, 13, 18, 23, 31, 34, 38, 39, 41]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 3 rule :=
  Lift.compatible (k:=42) (rs:=[3, 8, 13, 18, 23, 31, 34, 38, 39, 41]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 43 schedule 2424759 (start 164) gridSmall43x10797794 := runSmall43x10797794

theorem grid : Lift.gate 43 28 164 frame split 10798075
    (Carrier.stop 43 schedule gridSmall43x10797794) = true := by decide +kernel

theorem entered : Lift.Entry rule 10798075 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 10798075 (Lift.period 3) = turns split :=
  Lift.order (m:=3) (d:=split) (F:=frame) (w:=rule) (T:=10798075) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (10798075+i)) 332 (-2,-2) :=
  Lift.carried (m:=3) (d:=split) (F:=frame) (w:=rule) (T:=10798075) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 10798075 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small43x10797794
