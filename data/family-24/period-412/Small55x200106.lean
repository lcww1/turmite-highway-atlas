import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall55x200106 55 0x1002000001000001000000001000001002003000000001000001000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004 48 "" 16384 48324
#last_grid gridSmall55x200106 runSmall55x200106

namespace Small55x200106
def rule := Lift.literal 54 [4, 10, 16, 22, 28, 33, 34, 35, 37, 39, 40, 44, 46, 47, 49, 51, 54]
def split : Second.Split 4 := ⟨1,1,2,0,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,-72),.south⟩
def schedule := 0x1002000001000001000000001000001002003000000001000001000000000001002003004000001002003004005000001002003004005000001002003004005000001002003004005000001002003004

theorem valid : Carrier.Law rule 55 schedule :=
  Lift.checked (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 37, 39, 40, 44, 46, 47, 49, 51, 54]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 4 rule :=
  Lift.compatible (k:=54) (rs:=[4, 10, 16, 22, 28, 33, 34, 35, 37, 39, 40, 44, 46, 47, 49, 51, 54]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 55 schedule 48324 (start 48) gridSmall55x200106 := runSmall55x200106

theorem grid : Lift.gate 55 18 48 frame split 200209
    (Carrier.stop 55 schedule gridSmall55x200106) = true := by decide +kernel

theorem entered : Lift.Entry rule 200209 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 200209 (Lift.period 4) = turns split :=
  Lift.order (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=200209) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (200209+i)) 412 (-2,-2) :=
  Lift.carried (m:=4) (d:=split) (F:=frame) (w:=rule) (T:=200209) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 200209 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small55x200106
