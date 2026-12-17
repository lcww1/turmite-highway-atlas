import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x243153 72 0x7000000000001002003004005006007000001000001000000001002003004000001002003004000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 42 "" 16384 37797
#last_grid gridSmall72x243153 runSmall72x243153

namespace Small72x243153
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 50, 55, 56, 58, 60, 68, 69, 70]
def split : Second.Split 6 := ⟨1,3,3,2,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-31,-13),.west⟩
def schedule := 0x7000000000001002003004005006007000001000001000000001002003004000001002003004000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 50, 55, 56, 58, 60, 68, 69, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 50, 55, 56, 58, 60, 68, 69, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 37797 (start 42) gridSmall72x243153 := runSmall72x243153

theorem grid : Lift.gate 72 73 42 frame split 243582
    (Carrier.stop 72 schedule gridSmall72x243153) = true := by decide +kernel

theorem entered : Lift.Entry rule 243582 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 243582 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=243582) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (243582+i)) 572 (-2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=243582) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 243582 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x243153
