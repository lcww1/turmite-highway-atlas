import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x79799 72 0x7008009000000001000001002003004005006000000001002003000000001002000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 28 "" 16384 12553
#last_grid gridSmall72x79799 runSmall72x79799

namespace Small72x79799
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 47, 49, 52, 53, 57, 58, 65, 67, 68]
def split : Second.Split 6 := ⟨1,3,6,2,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(10,-26),.east⟩
def schedule := 0x7008009000000001000001002003004005006000000001002003000000001002000001000001000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 52, 53, 57, 58, 65, 67, 68]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 47, 49, 52, 53, 57, 58, 65, 67, 68]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 12553 (start 28) gridSmall72x79799 := runSmall72x79799

theorem grid : Lift.gate 72 14 28 frame split 80224
    (Carrier.stop 72 schedule gridSmall72x79799) = true := by decide +kernel

theorem entered : Lift.Entry rule 80224 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 80224 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=80224) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (80224+i)) 572 (2,-2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=80224) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 80224 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x79799
