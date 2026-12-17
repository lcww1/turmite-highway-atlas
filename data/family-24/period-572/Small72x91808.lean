import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall72x91808 72 0x7000000000001002003000001000000001002003000000000001002003004005006007000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006 25 "" 16384 15242
#last_grid gridSmall72x91808 runSmall72x91808

namespace Small72x91808
def rule := Lift.literal 71 [6, 14, 22, 30, 38, 45, 46, 47, 55, 56, 57, 61, 62, 64, 68, 69, 70]
def split : Second.Split 6 := ⟨1,0,5,2,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(36,-13),.north⟩
def schedule := 0x7000000000001002003000001000000001002003000000000001002003004005006007000000000001002003004005006000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006007000001002003004005006

theorem valid : Carrier.Law rule 72 schedule :=
  Lift.checked (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 55, 56, 57, 61, 62, 64, 68, 69, 70]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 6 rule :=
  Lift.compatible (k:=71) (rs:=[6, 14, 22, 30, 38, 45, 46, 47, 55, 56, 57, 61, 62, 64, 68, 69, 70]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 72 schedule 15242 (start 25) gridSmall72x91808 := runSmall72x91808

theorem grid : Lift.gate 72 54 25 frame split 91935
    (Carrier.stop 72 schedule gridSmall72x91808) = true := by decide +kernel

theorem entered : Lift.Entry rule 91935 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 91935 (Lift.period 6) = turns split :=
  Lift.order (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=91935) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (91935+i)) 572 (2,2) :=
  Lift.carried (m:=6) (d:=split) (F:=frame) (w:=rule) (T:=91935) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 91935 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small72x91808
